import OMAReductions.R_Erdos288_erdos_288_R2
import Mathlib

-- Reduction Erdos288.erdos_288.R2.H2.R4 of step Erdos288.erdos_288.R2.H2
-- Credit: @MBimrose.
--
-- ## What is new compared with R1 and R2
--
-- `R1` split the target into the singleton residual `H1` (`c = d`) and the two-block residual
-- (`c < d`).  `R2` cut the two-block residual down with an unconditional nonexistence theorem:
-- if a prime power `p^k` lies in `[c,d]` and in its upper half `2*p^k > d`, there is NO solution
-- at all, whatever the first block is; in particular there is none when `2*c <= d` (Bertrand
-- supplies the prime `p` with `d/2 < p <= d`).
--
-- This file adds the short-first-block case `b < 2*a`, which `R2` left inside its `H2`.  There
-- the two elementary inequalities proved below close two whole regions, again unconditionally:
--
--   * `2*(b-a)+3 <= a` (short blocks): the total lies in `(0,1)`, so it is not an integer;
--   * `6*(b-a) < c` (wide separation) and `8 <= a`: same conclusion.
--
-- So the target splits into three residuals, each strictly smaller than the corresponding
-- stratum of the target and each with the same conclusion:
--
--   * `H1`: `c = d`, `2*a <= b` (the `|I_2| = 1` case, long first block);
--   * `H2`: `c < d`, `2*a <= b`, `d < 2*c`, no prime power in the upper half of `[c,d]`;
--   * `H3`: `c < d`, `b < 2*a` outside both regions above, `d < 2*c`, no prime power in the
--     upper half of `[c,d]`.
--
-- `R4` adds one more unconditional narrowing, to residual `H1` only.  In the singleton case
-- (`c = d`) the equation `Σ_{x ∈ [a,b]} 1/x + 1/c = n` forces `c` to divide the `lcm` of the
-- first block (`singleton_c_dvd_lcm` below): with `D = lcm(a..b)` and `N = Σ D/x` one has
-- `c*N + D = n*D*c`, hence `D = c*(n*D - N)`.  Consequently `H1` of this file carries the extra
-- hypothesis `c ∣ lcm(a..b)` (i.e. `c` is `b`-smooth: every prime factor of `c` is at most `b`),
-- which is a theorem of this file, so `H1` here is **strictly weaker** than `H1` of `R3`.
--
-- ## Why this is a reduction and not a weakening
--
-- Every hypothesis added is a theorem of this file (the prime-power law, `d < 2*c`, and the two
-- estimate regions), or a case split of hypotheses of the target.  Conversely each `H_i` is an
-- instance of the target (`d := c`, respectively `c < d` with `d < 2*c`), so the target implies
-- all three, and `main` shows the three residuals together with the proved short-first-block
-- singleton case (`b < 2*a`, `c = d`, `B = 9`) give the target back, with `B = B1+B2+B3+9`.
-- The `B = 9` estimate and the two-block estimates are Mathlib-only mathematics restated here,
-- because a submitted file may not import another proof file of this repository: reuse is by
-- copying, never by import.
--
-- ## What is not closed
--
-- `H1` is the `|I_2| = 1` problem in the long-first-block regime, `H2` and `H3` are the
-- two-block problem in the prime-power-free tail above the largest prime power `<= d`.  No
-- estimate of the shape used here can close them: the two-block total does exceed `1` in the
-- residual range (witness `a,b,c,d = 3,5,6,7`, total `153/140`), so the remaining step is
-- arithmetic (denominators), not analytic.

namespace OMA.R_Erdos288_erdos_288_R2_H2_R4

open Finset

open scoped BigOperators

/-! ## Nonexistence of a two-block solution: the modular argument

The headlines `no_two_block_solution_of_prime_pow` and
`no_two_block_solution_of_two_c_le_d` are unconditional; what follows only assembles them with the
singleton estimate. -/

/- Throughout: `((Finset.Icc a b).lcm id)` is `lcm(a, a+1, …, b)` and `(∑ x ∈ Finset.Icc a b, ((Finset.Icc a b).lcm id : ℕ) / x)` is
`Σ_{x=a}^{b} ((Finset.Icc a b).lcm id) / x`, written out in full because a reduction file may only declare the
`H` definitions (lemmas are fine).  The lemma names keep the shorthand. -/

theorem dvd_blockLcm {a b x : ℕ} (hx : x ∈ Finset.Icc a b) : x ∣ ((Finset.Icc a b).lcm id) :=
  Finset.dvd_lcm hx

theorem blockLcm_pos (a b : ℕ) (ha : 1 ≤ a) (_hab : a ≤ b) : 0 < ((Finset.Icc a b).lcm id) := by
  refine Nat.pos_of_ne_zero ?_
  rw [Finset.lcm_ne_zero_iff]
  intro x hx hx0
  obtain ⟨hax, _⟩ := Finset.mem_Icc.mp hx
  have hx0' : x = 0 := hx0
  omega

/-- The classical identity: the block sum of reciprocals is `blockNum / blockLcm`. -/
theorem block_sum_eq (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
      = (((∑ x ∈ Finset.Icc a b, ((Finset.Icc a b).lcm id : ℕ) / x) : ℕ) : ℚ) / ((((Finset.Icc a b).lcm id) : ℕ) : ℚ) := by
  have hLpos : 0 < ((Finset.Icc a b).lcm id) := blockLcm_pos a b ha hab
  have hsum : (((∑ x ∈ Finset.Icc a b, ((Finset.Icc a b).lcm id : ℕ) / x) : ℕ) : ℚ)
      = ((((Finset.Icc a b).lcm id) : ℕ) : ℚ) * ∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹ := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl (fun x hx => ?_)
    obtain ⟨hax, _⟩ := Finset.mem_Icc.mp hx
    have hxpos : (0 : ℕ) < x := lt_of_lt_of_le ha hax
    have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hxpos.ne'
    have hcast : ((((Finset.Icc a b).lcm id : ℕ) / x : ℕ) : ℚ) * (x : ℚ) = (((Finset.Icc a b).lcm id : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (dvd_blockLcm hx)]
    rw [← hcast, mul_assoc, mul_inv_cancel₀ hx', mul_one]
  rw [hsum, mul_div_cancel_left₀ _ (by exact_mod_cast hLpos.ne')]

/-! ### Prime powers inside an `lcm` -/

/-- For a prime `p`, `p^k` divides `lcm u v` iff it divides one of `u`, `v`.
This is "`v_p(lcm) = max(v_p u, v_p v)`" in divisibility form. -/
theorem prime_pow_dvd_nat_lcm_iff {p k u v : ℕ} (hp : p.Prime) (hu : u ≠ 0) (hv : v ≠ 0) :
    p ^ k ∣ Nat.lcm u v ↔ p ^ k ∣ u ∨ p ^ k ∣ v := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hu hv),
    hp.pow_dvd_iff_le_factorization hu, hp.pow_dvd_iff_le_factorization hv,
    Nat.factorization_lcm hu hv, Finsupp.sup_apply, le_max_iff]

/-- For a prime `p` and `1 ≤ k`, `p^k` divides `s.lcm f` iff it divides some `f x`, `x ∈ s`. -/
theorem prime_pow_dvd_finset_lcm_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ∀ (s : Finset ℕ) (f : ℕ → ℕ), (∀ x ∈ s, f x ≠ 0) →
      (p ^ k ∣ s.lcm f ↔ ∃ x ∈ s, p ^ k ∣ f x) := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
      intro f _
      refine Iff.intro ?_ ?_
      · intro h
        rw [Finset.lcm_empty] at h
        have h2 : 2 ≤ p ^ k := by
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ k := Nat.pow_le_pow_right (n := p) hp.pos hk
        have : p ^ k ≤ 1 := Nat.le_of_dvd (by norm_num) h
        omega
      · rintro ⟨x, hx, _⟩
        have := Finset.notMem_empty x
        exact absurd hx this
  | insert a s ha ih =>
      intro f hf
      have hfs : ∀ x ∈ s, f x ≠ 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
      have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
      have hslcm : s.lcm f ≠ 0 := Finset.lcm_ne_zero_iff.mpr hfs
      rw [Finset.lcm_insert]
      change p ^ k ∣ Nat.lcm (f a) (s.lcm f) ↔ ∃ x ∈ insert a s, p ^ k ∣ f x
      rw [prime_pow_dvd_nat_lcm_iff hp hfa hslcm, ih f hfs]
      constructor
      · rintro (h | ⟨x, hx, hx'⟩)
        · exact ⟨a, Finset.mem_insert_self a s, h⟩
        · exact ⟨x, Finset.mem_insert_of_mem hx, hx'⟩
      · rintro ⟨x, hx, hxdvd⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl hxdvd
        · exact Or.inr ⟨x, hx, hxdvd⟩

/-! ### The headline -/

/-- **No two-block solution when a prime power `q = p^k` lies in `(d/2, d] ∩ [c, d]`.** -/
theorem no_two_block_solution_of_prime_pow :
    ∀ a b c d p k n : ℕ, 1 ≤ a → a ≤ b → b < c → c ≤ p ^ k → p ^ k ≤ d → d < 2 * (p ^ k) →
      p.Prime → 0 < k →
      ¬ ((∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ y ∈ Finset.Icc c d, ((y : ℕ) : ℚ)⁻¹) = ((n : ℕ) : ℚ)) := by
  intro a b c d p k n ha hab hbc hcq hqd hd2q hpprime hk heq
  have hpFact : Fact p.Prime := ⟨hpprime⟩
  have hc1 : 1 ≤ c := by omega
  have hcd : c ≤ d := by omega
  have hqpos : 0 < p ^ k := pow_pos hpprime.pos k
  have hmem_q : p ^ k ∈ Finset.Icc c d := Finset.mem_Icc.mpr ⟨hcq, hqd⟩
  ----------------------------------------------------------------------------------------------
  -- (0) convert the rational equation into an integer one
  ----------------------------------------------------------------------------------------------
  have hD1pos : 0 < ((Finset.Icc a b).lcm id) := blockLcm_pos a b ha hab
  have hD2pos : 0 < ((Finset.Icc c d).lcm id) := blockLcm_pos c d hc1 hcd
  have hsum1 := block_sum_eq a b ha hab
  have hsum2 := block_sum_eq c d hc1 hcd
  rw [hsum1, hsum2] at heq
  have hL1 : ((((Finset.Icc a b).lcm id) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD1pos.ne'
  have hL2 : ((((Finset.Icc c d).lcm id) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD2pos.ne'
  have hkey : (∑ x ∈ Finset.Icc a b, ((Finset.Icc a b).lcm id : ℕ) / x) * ((Finset.Icc c d).lcm id) + (∑ x ∈ Finset.Icc c d, ((Finset.Icc c d).lcm id : ℕ) / x) * ((Finset.Icc a b).lcm id)
      = n * (((Finset.Icc a b).lcm id) * ((Finset.Icc c d).lcm id)) := by
    have hq : (((∑ x ∈ Finset.Icc a b, ((Finset.Icc a b).lcm id : ℕ) / x) * ((Finset.Icc c d).lcm id) + (∑ x ∈ Finset.Icc c d, ((Finset.Icc c d).lcm id : ℕ) / x) * ((Finset.Icc a b).lcm id) : ℕ) : ℚ)
        = ((n * (((Finset.Icc a b).lcm id) * ((Finset.Icc c d).lcm id)) : ℕ) : ℚ) := by
      push_cast
      push_cast at heq
      rw [div_add_div _ _ hL1 hL2] at heq
      rw [div_eq_iff (mul_ne_zero hL1 hL2)] at heq
      linarith
    exact_mod_cast hq
  ----------------------------------------------------------------------------------------------
  -- (1) the upper block: `p^k ∣ D2` and `v_p(D2) = k`
  ----------------------------------------------------------------------------------------------
  have hpD2 : p ^ k ∣ ((Finset.Icc c d).lcm id) := dvd_blockLcm hmem_q
  -- the only element of `[c,d]` divisible by `p^k` is `p^k` itself
  have key_y : ∀ y ∈ Finset.Icc c d, p ^ k ∣ y → y = p ^ k := by
    intro y hy hdvd
    obtain ⟨t, ht⟩ := hdvd
    obtain ⟨hcy, hyd⟩ := Finset.mem_Icc.mp hy
    have hy1 : 0 < y := by omega
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      omega
    have hlt : t < 2 := by
      have h1 : y < 2 * p ^ k := by omega
      rw [ht, Nat.mul_comm 2 (p ^ k)] at h1
      exact Nat.lt_of_mul_lt_mul_left h1
    have ht1 : t = 1 := by omega
    rw [ht, ht1, Nat.mul_one]
  have hne_pk1 : ¬ p ^ (k + 1) ∣ ((Finset.Icc c d).lcm id) := by
    intro h
    have hf : ∀ x ∈ Finset.Icc c d, id x ≠ 0 := by
      intro x hx hx0
      obtain ⟨hcx, _⟩ := Finset.mem_Icc.mp hx
      have hx0' : x = 0 := hx0
      omega
    have h2 := (prime_pow_dvd_finset_lcm_iff hpprime (by omega : 1 ≤ k + 1)
      (Finset.Icc c d) id hf).mp h
    obtain ⟨y, hy, hy'⟩ := h2
    have hpk_y : p ^ k ∣ y := (pow_dvd_pow p (by omega : k ≤ k + 1)).trans hy'
    have hyq : y = p ^ k := key_y y hy hpk_y
    rw [hyq] at hy'
    have hle : p ^ (k + 1) ≤ p ^ k := Nat.le_of_dvd hqpos hy'
    have hge : p ^ k * 2 ≤ p ^ (k + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ hpprime.two_le
    omega
  have hD1ne : ((Finset.Icc a b).lcm id) ≠ 0 := hD1pos.ne'
  have hD2ne : ((Finset.Icc c d).lcm id) ≠ 0 := hD2pos.ne'
  have hvalD2 : padicValNat p (((Finset.Icc c d).lcm id)) = k := by
    have h1 : k ≤ padicValNat p (((Finset.Icc c d).lcm id)) := (padicValNat_dvd_iff_le hD2ne).mp hpD2
    have h2 : ¬ (k + 1) ≤ padicValNat p (((Finset.Icc c d).lcm id)) := fun h =>
      hne_pk1 ((padicValNat_dvd_iff_le hD2ne).mpr h)
    omega
  ----------------------------------------------------------------------------------------------
  -- (2) the lower block: `p^k ∤ D1`
  ----------------------------------------------------------------------------------------------
  have hne_pkD1 : ¬ p ^ k ∣ ((Finset.Icc a b).lcm id) := by
    intro h
    have hf : ∀ x ∈ Finset.Icc a b, id x ≠ 0 := by
      intro x hx hx0
      obtain ⟨hax, _⟩ := Finset.mem_Icc.mp hx
      have hx0' : x = 0 := hx0
      omega
    have h2 := (prime_pow_dvd_finset_lcm_iff hpprime hk (Finset.Icc a b) id hf).mp h
    obtain ⟨x, hx, hx'⟩ := h2
    obtain ⟨hax, hxb⟩ := Finset.mem_Icc.mp hx
    have hx1 : 0 < x := by omega
    have : p ^ k ≤ x := Nat.le_of_dvd hx1 hx'
    omega
  ----------------------------------------------------------------------------------------------
  -- (3) `p ∤ N2`
  ----------------------------------------------------------------------------------------------
  -- every `y ≠ p^k` in the upper block is at `p`-valuation `< k`, so `p ∣ D2 / y`
  have hpdiv : ∀ y ∈ Finset.Icc c d, y ≠ p ^ k → p ∣ ((Finset.Icc c d).lcm id) / y := by
    intro y hy hyq
    have hy1 : 0 < y := by
      obtain ⟨hcy, _⟩ := Finset.mem_Icc.mp hy
      omega
    have hvy : padicValNat p y < k := by
      have hnk : ¬ k ≤ padicValNat p y := by
        intro h
        exact hyq (key_y y hy ((padicValNat_dvd_iff_le hy1.ne').mpr h))
      omega
    have hdv : padicValNat p (((Finset.Icc c d).lcm id) / y) = padicValNat p (((Finset.Icc c d).lcm id)) - padicValNat p y :=
      padicValNat.div_of_dvd (dvd_blockLcm hy)
    refine dvd_of_one_le_padicValNat ?_
    rw [hdv, hvalD2]
    omega
  -- but `p ∤ D2 / p^k`
  have hpdivq : ¬ p ∣ ((Finset.Icc c d).lcm id) / p ^ k := by
    intro h
    have hm0 : ((Finset.Icc c d).lcm id) / p ^ k ≠ 0 := by
      intro h0
      have h1 : p ^ k * (((Finset.Icc c d).lcm id) / p ^ k) = ((Finset.Icc c d).lcm id) := Nat.mul_div_cancel' hpD2
      rw [h0, mul_zero] at h1
      omega
    have h1 := one_le_padicValNat_of_dvd hm0 h
    have h0 : padicValNat p (((Finset.Icc c d).lcm id) / p ^ k) = 0 := by
      rw [padicValNat.div_pow hpD2, hvalD2]
      omega
    omega
  have hpN2 : ¬ p ∣ (∑ x ∈ Finset.Icc c d, ((Finset.Icc c d).lcm id : ℕ) / x) := by
    intro h
    have hsplit : (∑ x ∈ Finset.Icc c d, ((Finset.Icc c d).lcm id : ℕ) / x)
        = ((Finset.Icc c d).lcm id) / p ^ k + ∑ y ∈ (Finset.Icc c d).erase (p ^ k), ((Finset.Icc c d).lcm id) / y := by
      rw [← Finset.add_sum_erase _ _ hmem_q]
    have hpe : p ∣ ∑ y ∈ (Finset.Icc c d).erase (p ^ k), ((Finset.Icc c d).lcm id) / y := by
      refine Finset.dvd_sum (fun y hy => ?_)
      obtain ⟨hyq, hy⟩ := Finset.mem_erase.mp hy
      exact hpdiv y hy hyq
    rw [hsplit] at h
    exact hpdivq ((Nat.dvd_add_iff_left hpe).mpr h)
  ----------------------------------------------------------------------------------------------
  -- (4) contradiction: `p^k` divides both `N1*D2` and `n*D1*D2`, but not `N2*D1`
  ----------------------------------------------------------------------------------------------
  have hpkN1D2 : p ^ k ∣ (∑ x ∈ Finset.Icc a b, ((Finset.Icc a b).lcm id : ℕ) / x) * ((Finset.Icc c d).lcm id) := Dvd.dvd.mul_left hpD2 _
  have hpkRHS : p ^ k ∣ n * (((Finset.Icc a b).lcm id) * ((Finset.Icc c d).lcm id)) :=
    Dvd.dvd.mul_left (hpD2.trans (Dvd.dvd.mul_left dvd_rfl _)) n
  have hpkN2D1 : p ^ k ∣ (∑ x ∈ Finset.Icc c d, ((Finset.Icc c d).lcm id : ℕ) / x) * ((Finset.Icc a b).lcm id) := by
    have hsum : p ^ k ∣ (∑ x ∈ Finset.Icc a b, ((Finset.Icc a b).lcm id : ℕ) / x) * ((Finset.Icc c d).lcm id) + (∑ x ∈ Finset.Icc c d, ((Finset.Icc c d).lcm id : ℕ) / x) * ((Finset.Icc a b).lcm id) := by
      rw [hkey]
      exact hpkRHS
    exact (Nat.dvd_add_iff_right hpkN1D2).mpr hsum
  have hcop : Nat.Coprime (p ^ k) ((∑ x ∈ Finset.Icc c d, ((Finset.Icc c d).lcm id : ℕ) / x)) :=
    (hpprime.coprime_iff_not_dvd.mpr hpN2).pow_left k
  exact hne_pkD1 (hcop.dvd_of_dvd_mul_right (by rwa [mul_comm] at hpkN2D1))

/-- **No two-block solution when `2c ≤ d`.**  There are no naturals `1 ≤ a ≤ b < c`, `2*c ≤ d`
and `n` with `Σ_{x=a}^{b} 1/x + Σ_{y=c}^{d} 1/y = n`. -/
theorem no_two_block_solution_of_two_c_le_d :
    ∀ a b c d n : ℕ, 1 ≤ a → a ≤ b → b < c → 2 * c ≤ d →
      ¬ ((∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ y ∈ Finset.Icc c d, ((y : ℕ) : ℚ)⁻¹) = ((n : ℕ) : ℚ)) := by
  intro a b c d n ha hab hbc h2cd heq
  have hc2 : 2 ≤ c := by omega
  have hd2 : 2 ≤ d := by omega
  -- Bertrand: a prime in `(d/2, d]`
  obtain ⟨p, hpprime, hpgt, hple⟩ := Nat.exists_prime_lt_and_le_two_mul (d / 2) (by omega)
  have hpd : p ≤ d := by omega
  have hpd2 : d < 2 * p := by
    have h := hpgt
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)] at h
    omega
  have hcp : c ≤ p := by omega
  exact no_two_block_solution_of_prime_pow a b c d p 1 n ha hab hbc
    (by simpa using hcp) (by simpa using hpd) (by simpa using hpd2) hpprime (by norm_num) heq

lemma inv_add_le (a i : ℕ) (ha : 1 ≤ a) (hi : i ≤ a) :
    (((a + i : ℕ)) : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ - (i : ℚ) / (2 * (a : ℚ) ^ 2) := by
  have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have hpos : (0 : ℚ) < (((a + i : ℕ)) : ℚ) := by
    exact_mod_cast (by omega : 0 < a + i)
  have hiq : (i : ℚ) ≤ (a : ℚ) := by exact_mod_cast hi
  rw [inv_eq_one_div, inv_eq_one_div, div_le_iff₀ hpos]
  have hkey : (1 / (a : ℚ) - (i : ℚ) / (2 * (a : ℚ) ^ 2)) * (((a + i : ℕ)) : ℚ)
      = 1 + (i : ℚ) * ((a : ℚ) - (i : ℚ)) / (2 * (a : ℚ) ^ 2) := by
    push_cast
    field_simp
    ring
  rw [hkey]
  have hnonneg : (0 : ℚ) ≤ (i : ℚ) * ((a : ℚ) - (i : ℚ)) / (2 * (a : ℚ) ^ 2) := by
    apply div_nonneg
    · nlinarith
    · positivity
  linarith

/-- Summed convexity estimate: for `m ≤ a + 1` and `a ≥ 1`,
`∑_{i<m} 1/(a+i) ≤ m/a - m(m-1)/(4a²)`. -/
lemma sum_range_inv_le (a m : ℕ) (ha : 1 ≤ a) (hm : m ≤ a + 1) :
    ∑ i ∈ Finset.range m, (((a + i : ℕ)) : ℚ)⁻¹
      ≤ (m : ℚ) / (a : ℚ) - (m : ℚ) * ((m : ℚ) - 1) / (4 * (a : ℚ) ^ 2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk1 : k ≤ a + 1 := by omega
    have hterm := inv_add_le a k ha (by omega : k ≤ a)
    have hid : ((((k + 1 : ℕ)) : ℚ)) / (a : ℚ)
          - ((((k + 1 : ℕ)) : ℚ)) * (((((k + 1 : ℕ)) : ℚ)) - 1) / (4 * (a : ℚ) ^ 2)
        = ((k : ℚ) / (a : ℚ) - (k : ℚ) * ((k : ℚ) - 1) / (4 * (a : ℚ) ^ 2))
          + ((a : ℚ)⁻¹ - (k : ℚ) / (2 * (a : ℚ) ^ 2)) := by
      push_cast
      field_simp
      ring
    rw [Finset.sum_range_succ, hid]
    linarith [ih hk1, hterm]

/-- `∑_{x ∈ [a,b]} 1/x = ∑_{i < b+1-a} 1/(a+i)`. -/
lemma Icc_inv_eq_range_sum (a b : ℕ) :
    (∑ x ∈ Finset.Icc a b, (((x : ℕ)) : ℚ)⁻¹)
      = ∑ i ∈ Finset.range (b + 1 - a), (((a + i : ℕ)) : ℚ)⁻¹ := by
  have hIcc : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]

/-- If `a ≥ 6`, `m ≤ a` and `a < c` then `m/a - m(m-1)/(4a²) + 1/c < 1`
(equivalently `(2a-m)² > m + 4a`, which holds since `a ≥ 6` and `m ≤ a`). -/
lemma bound_plus_inv_lt_one (a m c : ℕ) (ha : 6 ≤ a) (hm : m ≤ a) (hc : a < c) :
    (m : ℚ) / (a : ℚ) - (m : ℚ) * ((m : ℚ) - 1) / (4 * (a : ℚ) ^ 2)
      + ((c : ℕ) : ℚ)⁻¹ < 1 := by
  have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have hmq : (m : ℚ) ≤ (a : ℚ) := by exact_mod_cast hm
  have hcq : (a : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hcinv : ((c : ℕ) : ℚ)⁻¹ < (a : ℚ)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt haq hcq
  have hcore : (m : ℚ) / (a : ℚ) - (m : ℚ) * ((m : ℚ) - 1) / (4 * (a : ℚ) ^ 2)
      + (a : ℚ)⁻¹ < 1 := by
    have hden : (0 : ℚ) < 4 * (a : ℚ) ^ 2 := by positivity
    have hcomb : (m : ℚ) / (a : ℚ) - (m : ℚ) * ((m : ℚ) - 1) / (4 * (a : ℚ) ^ 2)
        + (a : ℚ)⁻¹
        = (4 * (a : ℚ) * (m : ℚ) - (m : ℚ) * ((m : ℚ) - 1) + 4 * (a : ℚ))
          / (4 * (a : ℚ) ^ 2) := by
      rw [inv_eq_one_div]
      field_simp
    rw [hcomb, div_lt_one hden]
    have h0a : (0 : ℚ) ≤ (a : ℚ) := le_of_lt haq
    have h2am : (a : ℚ) ≤ 2 * (a : ℚ) - (m : ℚ) := by linarith
    have hsq : (a : ℚ) ^ 2 ≤ (2 * (a : ℚ) - (m : ℚ)) ^ 2 := by
      have h := mul_self_le_mul_self h0a h2am
      simpa [pow_two] using h
    have ha6' : (6 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    have hm5 : (m : ℚ) + 4 * (a : ℚ) ≤ 5 * (a : ℚ) := by linarith
    have hquad : (0 : ℚ) < (a : ℚ) ^ 2 - (m : ℚ) - 4 * (a : ℚ) := by nlinarith
    nlinarith [hsq, hquad]
  linarith

/-- **The short-block singleton case.**  If `1 ≤ a`, `a ≤ b < 2a`, `b < c` and
`∑_{[a,b]} 1/x + 1/c = n` for a natural `n`, then `b ≤ 9`. -/
theorem singleton_small_le_nine : ∀ a b c n : ℕ, 1 ≤ a → a ≤ b → b < 2 * a → b < c →
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹ = ((n : ℕ) : ℚ) → b ≤ 9 := by
  intro a b c n ha hab hb2a hbc hsum
  by_contra hcon
  have hb10 : 10 ≤ b := by omega
  have ha6 : 6 ≤ a := by omega
  have hm_le : b + 1 - a ≤ a := by omega
  rw [Icc_inv_eq_range_sum a b] at hsum
  have hbnd := sum_range_inv_le a (b + 1 - a) ha (by omega)
  have hupper := bound_plus_inv_lt_one a (b + 1 - a) c ha6 hm_le (by omega)
  have hlt1 : (∑ i ∈ Finset.range (b + 1 - a), (((a + i : ℕ)) : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹ < 1 := by
    linarith
  have hcpos : (0 : ℚ) < ((c : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < c)
  have hcInv : (0 : ℚ) < ((c : ℕ) : ℚ)⁻¹ := inv_pos.mpr hcpos
  have hsum_pos : (0 : ℚ) < ∑ i ∈ Finset.range (b + 1 - a), (((a + i : ℕ)) : ℚ)⁻¹ := by
    apply Finset.sum_pos
    · intro i _
      have : (0 : ℚ) < (((a + i : ℕ)) : ℚ) := by
        exact_mod_cast (by omega : 0 < a + i)
      positivity
    · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hpos0 : (0 : ℚ) < ((n : ℕ) : ℚ) := by linarith
  have hnlt : ((n : ℕ) : ℚ) < 1 := by linarith
  have h1 : n < 1 := by exact_mod_cast hnlt
  have h2 : 0 < n := by exact_mod_cast hpos0
  omega

/- `(∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)` below always stands for the harmonic sum `Σ_{x ∈ Icc a b} 1/x`, written out in full
because a reduction file may only declare the `H` definitions (lemmas are fine): the lemma names
keep the shorthand. -/

@[simp] lemma A_self (c : ℕ) : (∑ x ∈ Finset.Icc c c, ((x : ℕ) : ℚ)⁻¹) = ((c : ℕ) : ℚ)⁻¹ := by
  simp

lemma A_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : 0 < (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) := by
  have h : ∀ x ∈ Finset.Icc a b, (0 : ℚ) < ((x : ℕ) : ℚ)⁻¹ := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans ha (Finset.mem_Icc.mp hx).1
    exact inv_pos.mpr (by exact_mod_cast hx1)
  exact Finset.sum_pos h ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩

/-- Every term of `(∑ x ∈ Finset.Icc lo hi, ((x : ℕ) : ℚ)⁻¹)` is at most `1/lo`. -/
lemma A_le_card_div {a b : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) := by
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
  have hterm : ∀ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹ ≤ ((a : ℕ) : ℚ)⁻¹ := by
    intro x hx
    have hax : a ≤ x := (Finset.mem_Icc.mp hx).1
    exact inv_anti₀ ha0 (by exact_mod_cast hax)
  calc (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ ∑ _x ∈ Finset.Icc a b, ((a : ℕ) : ℚ)⁻¹ := Finset.sum_le_sum hterm
    _ = ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv]

/-- `A` as a sum over an index range. -/
lemma A_eq_sum_range (a b : ℕ) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) = ∑ i ∈ Finset.range (b + 1 - a), ((a + i : ℕ) : ℚ)⁻¹ := by
  have e : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [e, Finset.sum_Ico_eq_sum_range]

/-- Two-chunk estimate: keep the first `m` terms at rate `≤ 1/a` and the remaining ones at
rate `≤ 1/(a+m)`.  This is the engine of the sharp `b < 2a` estimates. -/
lemma A_le_two_chunks {a b m : ℕ} (ha : 1 ≤ a) (hm : m ≤ b + 1 - a) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ (m : ℚ) / (a : ℚ) + ((b + 1 - a - m : ℕ) : ℚ) / ((a + m : ℕ) : ℚ) := by
  set n := b + 1 - a with hn
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
  have ham0 : (0 : ℚ) < ((a + m : ℕ) : ℚ) := by
    have : 0 < a + m := by omega
    exact_mod_cast this
  rw [A_eq_sum_range, ← hn]
  have hsplit : ∑ i ∈ Finset.range n, ((a + i : ℕ) : ℚ)⁻¹
      = ∑ i ∈ Finset.range m, ((a + i : ℕ) : ℚ)⁻¹
        + ∑ i ∈ Finset.range (n - m), ((a + (m + i) : ℕ) : ℚ)⁻¹ := by
    conv_lhs => rw [← Nat.add_sub_cancel' hm]
    rw [Finset.sum_range_add]
  rw [hsplit]
  have h1 : ∑ i ∈ Finset.range m, ((a + i : ℕ) : ℚ)⁻¹ ≤ (m : ℚ) / (a : ℚ) := by
    have hterm : ∀ i ∈ Finset.range m, ((a + i : ℕ) : ℚ)⁻¹ ≤ ((a : ℕ) : ℚ)⁻¹ := by
      intro i _
      exact inv_anti₀ ha0 (by exact_mod_cast (show a ≤ a + i by omega))
    calc ∑ i ∈ Finset.range m, ((a + i : ℕ) : ℚ)⁻¹
        ≤ ∑ _i ∈ Finset.range m, ((a : ℕ) : ℚ)⁻¹ := Finset.sum_le_sum hterm
      _ = (m : ℚ) / (a : ℚ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]
  have h2 : ∑ i ∈ Finset.range (n - m), ((a + (m + i) : ℕ) : ℚ)⁻¹
      ≤ ((n - m : ℕ) : ℚ) / ((a + m : ℕ) : ℚ) := by
    have hterm : ∀ i ∈ Finset.range (n - m),
        ((a + (m + i) : ℕ) : ℚ)⁻¹ ≤ ((a + m : ℕ) : ℚ)⁻¹ := by
      intro i _
      exact inv_anti₀ ham0 (by exact_mod_cast (show a + m ≤ a + (m + i) by omega))
    calc ∑ i ∈ Finset.range (n - m), ((a + (m + i) : ℕ) : ℚ)⁻¹
        ≤ ∑ _i ∈ Finset.range (n - m), ((a + m : ℕ) : ℚ)⁻¹ := Finset.sum_le_sum hterm
      _ = ((n - m : ℕ) : ℚ) / ((a + m : ℕ) : ℚ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]
  linarith

/-- **Half-block estimate, sharp form.**  (∑ x ∈ Finset.Icc short lower, ((x : ℕ) : ℚ)⁻¹) block (`b < 2a`) with `a ≥ 8`
contributes at most `5/6`. -/
theorem A_le_five_sixths {a b : ℕ} (ha : 8 ≤ a) (hb : b < 2 * a) : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ 5 / 6 := by
  rcases le_or_gt a b with hab | hba
  · have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
    have hm4n : 4 ≤ a / 2 := by omega
    have hmq : ((a / 2 : ℕ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast (show a / 2 ≤ a by omega)
    rcases le_or_gt (b + 1 - a) (a / 2) with hn | hn
    · -- few terms: the one-chunk estimate gives at most `1/2`
      have h1 := A_le_card_div (show 1 ≤ a by omega) hab
      have hcast : ((b + 1 - a : ℕ) : ℚ) ≤ ((a / 2 : ℕ) : ℚ) := by exact_mod_cast hn
      have h2 : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ (1 : ℚ) / 2 := by
        refine h1.trans ?_
        rw [div_le_div_iff₀ ha0 (by norm_num : (0 : ℚ) < 2)]
        have h2m : 2 * ((a / 2 : ℕ) : ℚ) ≤ (a : ℚ) := by
          exact_mod_cast (show 2 * (a / 2) ≤ a by omega)
        linarith only [hcast, h2m]
      linarith only [h2]
    · -- two-chunk estimate, then a pure polynomial inequality
      have h1 := A_le_two_chunks (a := a) (b := b) (m := a / 2) (show 1 ≤ a by omega) hn.le
      have hnsub_nat : b + 1 - a - a / 2 ≤ a - a / 2 := by omega
      have hnsub : ((b + 1 - a - a / 2 : ℕ) : ℚ) ≤ (a : ℚ) - ((a / 2 : ℕ) : ℚ) := by
        have := Nat.cast_le (α := ℚ) |>.mpr hnsub_nat
        rwa [Nat.cast_sub (show a / 2 ≤ a by omega)] at this
      have ham0 : (0 : ℚ) < ((a + a / 2 : ℕ) : ℚ) := by
        have : 0 < a + a / 2 := by omega
        exact_mod_cast this
      have hstep : ((b + 1 - a - a / 2 : ℕ) : ℚ) / ((a + a / 2 : ℕ) : ℚ)
          ≤ ((a : ℚ) - ((a / 2 : ℕ) : ℚ)) / ((a + a / 2 : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right hnsub ham0.le
      have key : ((a / 2 : ℕ) : ℚ) / (a : ℚ)
          + ((a : ℚ) - ((a / 2 : ℕ) : ℚ)) / ((a + a / 2 : ℕ) : ℚ) ≤ 5 / 6 := by
        have hcast : ((a + a / 2 : ℕ) : ℚ) = (a : ℚ) + ((a / 2 : ℕ) : ℚ) := by
          push_cast; ring
        have h2m : 2 * ((a / 2 : ℕ) : ℚ) ≤ (a : ℚ) := by
          exact_mod_cast (show 2 * (a / 2) ≤ a by omega)
        have hm2 : (a : ℚ) ≤ 2 * ((a / 2 : ℕ) : ℚ) + 1 := by
          exact_mod_cast (show a ≤ 2 * (a / 2) + 1 by omega)
        have hmq4 : (4 : ℚ) ≤ ((a / 2 : ℕ) : ℚ) := by exact_mod_cast hm4n
        rw [hcast]
        have hprod : ((a : ℚ) - 2 * ((a / 2 : ℕ) : ℚ)) * ((a : ℚ) - 3 * ((a / 2 : ℕ) : ℚ)) ≤ 0 := by
          have hA : (0 : ℚ) ≤ (a : ℚ) - 2 * ((a / 2 : ℕ) : ℚ) := by linarith only [h2m]
          have hB : (a : ℚ) - 3 * ((a / 2 : ℕ) : ℚ) ≤ 0 := by linarith only [hm2, hmq4]
          exact mul_nonpos_of_nonneg_of_nonpos hA hB
        have heq : ((a / 2 : ℕ) : ℚ) / (a : ℚ)
            + ((a : ℚ) - ((a / 2 : ℕ) : ℚ)) / ((a : ℚ) + ((a / 2 : ℕ) : ℚ))
            = (((a / 2 : ℕ) : ℚ) * ((a : ℚ) + ((a / 2 : ℕ) : ℚ))
                + ((a : ℚ) - ((a / 2 : ℕ) : ℚ)) * (a : ℚ))
              / ((a : ℚ) * ((a : ℚ) + ((a / 2 : ℕ) : ℚ))) := by
          field_simp
        rw [heq, div_le_iff₀ (by positivity)]
        nlinarith only [hprod]
      linarith only [h1, hstep, key]
  · -- empty block (`b < a`): the sum is `0`
    have hempty : Finset.Icc a b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      simp only [Finset.mem_Icc] at hx
      omega
    rw [hempty, Finset.sum_empty]
    norm_num

/-- **Item (C) of the brief.**  `8 ≤ a → b < 2a → (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ 11/12`
(stated in `ℚ` with the same `A` as the stratum). -/
theorem A_le_eleven_twelfths {a b : ℕ} (ha : 8 ≤ a) (hb : b < 2 * a) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ 11 / 12 := by
  have := A_le_five_sixths ha hb
  linarith only [this]

/-! ### The elementary half of the stratum

Throughout: `x = b - a ≥ 2` (because `1 ≤ d - c < b - a`), the lower block has `x + 1 ≤ a`
terms each `≤ 1/a`, and the upper block has `d + 1 - c ≤ x` terms starting at
`c ≥ b + 1 = a + x + 1`, so it contributes at most `x/c`. -/

/-- **Item (B) of the brief.**  Elementary half of the stratum: if the lower block is not too
close to `2a`, i.e. `2*(b-a)+3 ≤ a` (equivalently `3*(b-a)+3 ≤ b`), then the two harmonic
sums add up to strictly less than `1`.  The bounds used are `5/6` for the (crude)
`(x+1)/a` part and `1/3` for the upper block. -/
theorem total_lt_one_nondeep {a b c d : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (_hb2 : b < 2 * a) (hbc : b < c) (hcd : c < d)
    (hlen : d - c < b - a) (hnd : 2 * (b - a) + 3 ≤ a) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) < 1 := by
  -- lower block: at most `(x+1)/a < 1/2`
  have h1 : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ ((b - a + 1 : ℕ) : ℚ) / (a : ℚ) := by
    have h := A_le_card_div ha hab
    have e : b + 1 - a = b - a + 1 := by omega
    rwa [e] at h
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
  have hb1 : ((b - a + 1 : ℕ) : ℚ) / (a : ℚ) < 1 / 2 := by
    have h2 : 2 * ((b - a + 1 : ℕ) : ℚ) < (a : ℚ) := by
      have : 2 * (b - a + 1) < a := by omega
      exact_mod_cast this
    rw [div_lt_iff₀ ha0]
    linarith only [h2]
  -- upper block: at most `x/c < 1/3`
  have hc1 : 1 ≤ c := by omega
  have hcd' : c ≤ d := by omega
  have hc0 : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (show 0 < c by omega)
  have h2 : (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) ≤ ((b - a : ℕ) : ℚ) / (c : ℚ) := by
    have h := A_le_card_div hc1 hcd'
    have e : ((d + 1 - c : ℕ) : ℚ) ≤ ((b - a : ℕ) : ℚ) := by
      have : d + 1 - c ≤ b - a := by omega
      exact_mod_cast this
    exact h.trans (div_le_div_of_nonneg_right e hc0.le)
  have hb2' : ((b - a : ℕ) : ℚ) / (c : ℚ) < 1 / 3 := by
    have h3 : 3 * ((b - a : ℕ) : ℚ) < (c : ℚ) := by
      have : 3 * (b - a) < c := by omega
      exact_mod_cast this
    rw [div_lt_iff₀ hc0]
    linarith only [h3]
  linarith only [h1, hb1, h2, hb2']

/-- **Item (B) of the brief, second form.**  In the range `2*(b-a)+3 ≤ a` the stratum has no
solution at all — not even with `n = 0` or `n = 1` — because its total is a positive number
below `1`. -/
theorem no_solution_nondeep {a b c d n : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb2 : b < 2 * a) (hbc : b < c) (hcd : c < d)
    (hlen : d - c < b - a) (hnd : 2 * (b - a) + 3 ≤ a)
    (hsum : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) = (n : ℚ)) : False := by
  have hlt := total_lt_one_nondeep ha hab hb2 hbc hcd hlen hnd
  have hpos : 0 < (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) := by
    have h1 := A_pos ha hab
    have h2 := A_pos (show 1 ≤ c by omega) (show c ≤ d by omega)
    linarith only [h1, h2]
  rw [hsum] at hlt hpos
  have hn0 : (0 : ℚ) < (n : ℚ) := hpos
  have hn1 : (n : ℚ) < 1 := hlt
  have hn0' : 0 < n := by exact_mod_cast hn0
  have hn1' : n < 1 := by exact_mod_cast hn1
  omega

/-- **Second elementary region: wide separation.**  If in addition the upper block starts far
enough to the right, `6*(b-a) < c`, then the half-block estimate `(∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ 5/6` (item (C)) plus
the crude bound `(∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) ≤ (b-a)/c < 1/6` again force the total below `1`, for *every*
`b < 2*a`, however close to `2*a` it is. -/
theorem total_lt_one_wide {a b c d : ℕ} (ha : 8 ≤ a) (_hab : a ≤ b) (hb2 : b < 2 * a)
    (_hbc : b < c) (hcd : c < d) (hlen : d - c < b - a) (hc : 6 * (b - a) < c) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) < 1 := by
  have h1 : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ 5 / 6 := A_le_five_sixths ha hb2
  have hc0 : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (show 0 < c by omega)
  have h2 : (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) ≤ ((b - a : ℕ) : ℚ) / (c : ℚ) := by
    have h := A_le_card_div (show 1 ≤ c by omega) (show c ≤ d by omega)
    have e : ((d + 1 - c : ℕ) : ℚ) ≤ ((b - a : ℕ) : ℚ) := by
      have : d + 1 - c ≤ b - a := by omega
      exact_mod_cast this
    exact h.trans (div_le_div_of_nonneg_right e hc0.le)
  have h3 : ((b - a : ℕ) : ℚ) / (c : ℚ) < 1 / 6 := by
    have h6 : 6 * ((b - a : ℕ) : ℚ) < (c : ℚ) := by
      have : 6 * (b - a) < c := hc
      exact_mod_cast this
    rw [div_lt_iff₀ hc0]
    linarith only [h6]
  linarith only [h1, h2, h3]

/-- Wide-separation form of `no_solution_nondeep`. -/
theorem no_solution_wide {a b c d n : ℕ} (ha : 8 ≤ a) (hab : a ≤ b) (hb2 : b < 2 * a)
    (hbc : b < c) (hcd : c < d) (hlen : d - c < b - a) (hc : 6 * (b - a) < c)
    (hsum : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) = (n : ℚ)) : False := by
  have hlt := total_lt_one_wide ha hab hb2 hbc hcd hlen hc
  have hpos : 0 < (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) := by
    have h1 := A_pos (show 1 ≤ a by omega) hab
    have h2 := A_pos (show 1 ≤ c by omega) (show c ≤ d by omega)
    linarith only [h1, h2]
  rw [hsum] at hlt hpos
  have hn0 : (0 : ℚ) < (n : ℚ) := hpos
  have hn1 : (n : ℚ) < 1 := hlt
  have hn0' : 0 < n := by exact_mod_cast hn0
  have hn1' : n < 1 := by exact_mod_cast hn1
  omega

/-- The stratum in its exact `∃ B, ∀ …` shape, carrying the extra hypothesis
`2*(b-a)+3 ≤ a`; there `B = 0` already works because there is no solution. -/
theorem stratum_nondeep : ∃ B : ℕ, ∀ a b c d n : ℕ, 1 ≤ a → a ≤ b → b < 2 * a → b < c →
    c < d → d - c < b - a → 2 * (b - a) + 3 ≤ a →
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) = ((n : ℕ) : ℚ) → b ≤ B :=
  ⟨0, fun _a _b _c _d _n ha hab hb2 hbc hcd hlen hnd hsum =>
    absurd hsum (no_solution_nondeep ha hab hb2 hbc hcd hlen hnd)⟩

/-! ### Why the complementary range needs arithmetic

The remaining range is `2*(b-a)+3 > a`, i.e. `b > (3a-3)/2` (the two blocks start to be
long).  There the estimate `(∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) < 1` is simply **false** — the total can exceed `1`
— so no inequality argument can close the stratum; only an integrality (denominator/prime)
argument can.  The witness below is kernel-checked. -/

/-- In the complementary range the two sums can add up to more than `1`:
`a = 3, b = 5, c = 6, d = 7` satisfies every hypothesis of the stratum except integrality,
`2*(b-a)+3 = 7 > 3 = a`, and `A(3,5) + A(6,7) = 47/60 + 13/42 = 153/140 > 1`. -/
theorem total_can_exceed_one : ∃ a b c d : ℕ,
    1 ≤ a ∧ a ≤ b ∧ b < 2 * a ∧ b < c ∧ c < d ∧ d - c < b - a ∧ 1 < (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) :=
  ⟨3, 5, 6, 7, by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    have h1 : (∑ x ∈ Finset.Icc 3 5, ((x : ℕ) : ℚ)⁻¹) = 1 / 3 + 1 / 4 + 1 / 5 := by
      rw [A_eq_sum_range]; norm_num [Finset.sum_range_succ]
    have h2 : (∑ x ∈ Finset.Icc 6 7, ((x : ℕ) : ℚ)⁻¹) = 1 / 6 + 1 / 7 := by
      rw [A_eq_sum_range]; norm_num [Finset.sum_range_succ]
    rw [h1, h2]
    norm_num⟩

/-! ### Narrowing the residual region (upper-half prime powers)

In this stratum the upper block satisfies `d < 2*c` (`upper_block_lt_two_mul` below).  This
only places the whole upper block inside the doubling window; it does **not** imply
`d < 2*(p^k)` for every prime power `p^k` in `[c,d]`.  The prime-power exclusion theorem
applies only to prime powers in the upper half of `[c,d]`, i.e. those satisfying
`d < 2*(p^k)`.

The lemma `exists_multiple_four` records that a block with `c + 3 ≤ d` contains a multiple
of `4`, but it gives no information about whether that multiple lies in the upper half.
Thus it cannot be composed with the prime-power theorem to rule out `d - c ≥ 3`; the
residual discussion must keep the upper-half prime-power hypothesis explicit. -/

/-- In this stratum the upper block satisfies `d < 2*c` (`d - c < b - a ≤ b < c`). -/
lemma upper_block_lt_two_mul {a b c d : ℕ} (hab : a ≤ b) (hbc : b < c)
    (hlen : d - c < b - a) : d < 2 * c := by
  omega

/-- Any block of (`≥ 4` consecutive integers) `[c,d]` with `c + 3 ≤ d` contains a multiple of
`4`, i.e. a prime power `2 ^ 2`. -/
lemma exists_multiple_four {c d : ℕ} (hcd : c + 3 ≤ d) : ∃ y ∈ Finset.Icc c d, 4 ∣ y := by
  refine ⟨4 * ((c + 3) / 4), ?_, ⟨(c + 3) / 4, by ring⟩⟩
  simp only [Finset.mem_Icc]
  exact ⟨by have h := Nat.lt_div_mul_add (a := c + 3) (b := 4) (by norm_num); omega,
         by have := Nat.div_mul_le_self (c + 3) 4; omega⟩

/-- The same point for the estimate itself, not just for the truth: the crude bound used in
`total_lt_one_nondeep` (`(x+1)/a` for the lower block and `x/(b+1)` for the upper one, with
`x = b-a`) already exceeds `1` at `a = 5, b = 8` — just outside the range the crude estimates
can reach. -/
theorem card_bound_overshoots : ∃ a b : ℕ,
    1 ≤ a ∧ a ≤ b ∧ b < 2 * a ∧ 1 ≤ ((b + 1 - a : ℕ) : ℚ) / (a : ℚ)
      + ((b - a : ℕ) : ℚ) / ((b + 1 : ℕ) : ℚ) :=
  ⟨5, 8, by
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num⟩


/-! ## The residual, in the target's own currency

Three residuals, each strictly smaller than the corresponding stratum of the target:
`H1` is the singleton case in the long-first-block regime; `H2` is the two-block case there,
already cut down by the prime-power theorem; and `H3` is the short-first-block two-block case,
cut down both by the prime-power theorem and by the two estimates of `no_solution_nondeep` and
`no_solution_wide`. -/

/-- **Singleton rigidity.**  If `Σ_{x ∈ [a,b]} 1/x + 1/c` is an integer, then `c` divides the
`lcm` of the first block; in particular every prime factor of `c` is at most `b`. -/
theorem singleton_c_dvd_lcm {a b c n : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b < c)
    (hsum : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹ = ((n : ℕ) : ℚ)) :
    c ∣ ((Finset.Icc a b).lcm id) := by
  set D : ℕ := (Finset.Icc a b).lcm id with hD
  set N : ℕ := ∑ x ∈ Finset.Icc a b, D / x with hN
  have hDpos : 0 < D := blockLcm_pos a b ha hab
  have hcpos : 0 < c := by omega
  have hnpos : 0 < n := by
    have h1 : (0 : ℚ) < (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) := by
      refine Finset.sum_pos (fun x hx => ?_) ⟨a, Finset.mem_Icc.mpr ⟨le_refl a, hab⟩⟩
      have hx1 : (0 : ℕ) < x := lt_of_lt_of_le ha (Finset.mem_Icc.mp hx).1
      exact inv_pos.mpr (by exact_mod_cast hx1)
    have h2 : (0 : ℚ) < ((c : ℕ) : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast hcpos)
    have := hsum ▸ add_pos h1 h2
    exact_mod_cast this
  have hblock : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) = (N : ℚ) / (D : ℚ) :=
    block_sum_eq a b ha hab
  have hncast : ((n * c - 1 : ℕ) : ℚ) = ((n : ℕ) : ℚ) * ((c : ℕ) : ℚ) - 1 := by
    push_cast [Nat.cast_sub (show 1 ≤ n * c by have := Nat.mul_pos hnpos hcpos; omega)]
    ring
  have hmul : (N : ℚ) * (c : ℚ) + (D : ℚ)
      = ((n : ℕ) : ℚ) * ((D : ℕ) : ℚ) * ((c : ℕ) : ℚ) := by
    rw [hblock] at hsum
    field_simp at hsum ⊢
    linarith [hsum]
  have hex : c * (n * D) = c * N + D := by
    have hq : ((c * N : ℕ) : ℚ) + ((D : ℕ) : ℚ) = ((c * (n * D) : ℕ) : ℚ) := by
      push_cast
      nlinarith [hmul]
    exact_mod_cast hq.symm
  refine ⟨n * D - N, ?_⟩
  rw [Nat.mul_sub_left_distrib, hex, Nat.add_sub_cancel_left]

/-- **Residual 1** (the second block is the single term `1/c`): the `|I_2| = 1` case in the
long-first-block regime `2*a <= b`, with the rigidity conclusion `c ∣ lcm(a..b)` carried as an
extra hypothesis (a theorem of this file, `singleton_c_dvd_lcm`). -/
def H1 : Prop := ∃ B : ℕ, ∀ a b c n : ℕ, 1 ≤ a → a < b → 2 * a ≤ b → b < c →
  c ∣ ((Finset.Icc a b).lcm id) →
  (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹ = ((n : ℕ) : ℚ) → b ≤ B

/-- **Residual 2** (both blocks non-degenerate, second block inside the doubling window
`d < 2*c` and carrying no prime power in its upper half): the two-block case with
`2*a <= b`. -/
def H2 : Prop := ∃ B : ℕ, ∀ a b c d n : ℕ, 1 ≤ a → a ≤ b → 2 * a ≤ b → b < c → c < d →
  d < 2 * c → (∀ p k : ℕ, p.Prime → 0 < k → c ≤ p ^ k → p ^ k ≤ d → 2 * (p ^ k) ≤ d) →
  d - c < b - a → (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹)
      + (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹) = ((n : ℕ) : ℚ) → b ≤ B

/-- **Residual 3**: the two-block case with `b < 2*a`, outside both estimate regions (the
`b < 3*(a-1)/2` short-block region and the `6*(b-a) < c` wide-separation region), second block
again inside the doubling window with no prime power in its upper half. -/
def H3 : Prop := ∃ B : ℕ, ∀ a b c d n : ℕ, 1 ≤ a → a ≤ b → b < 2 * a → b < c → c < d →
  d < 2 * c → (∀ p k : ℕ, p.Prime → 0 < k → c ≤ p ^ k → p ^ k ≤ d → 2 * (p ^ k) ≤ d) →
  2 * (b - a) + 3 > a → (a ≤ 7 ∨ c ≤ 6 * (b - a)) → d - c < b - a →
  (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹)
      + (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹) = ((n : ℕ) : ℚ) → b ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos288_erdos_288_R2.H2 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩ ⟨B3, h3⟩
  refine ⟨B1 + B2 + B3 + 9, ?_⟩
  intro a b c d n ha hab hbc hcd hlt hsum
  rcases eq_or_lt_of_le hcd with hce | hclt
  · -- the second block is the single term `1/c`
    subst hce
    have hcc : (∑ x ∈ Finset.Icc c c, ((x : ℕ) : ℚ)⁻¹) = ((c : ℕ) : ℚ)⁻¹ := by simp
    have hsumS : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹
        = ((n : ℕ) : ℚ) := by
      rw [← hcc]
      exact hsum
    have hab_lt : a < b := by
      rw [Nat.sub_self] at hlt
      omega
    have hcdvd : c ∣ ((Finset.Icc a b).lcm id) := singleton_c_dvd_lcm (a := a) (b := b) (c := c) (n := n) ha hab hbc hsumS
    rcases lt_or_ge b (2 * a) with hsmall | hbig
    · have hb9 := singleton_small_le_nine a b c n ha hab hsmall hbc hsumS
      omega
    · have := h1 a b c n ha hab_lt hbig hbc hcdvd hsumS
      omega
  · -- both blocks non-degenerate: `2*c <= d` is impossible, so `d < 2*c`; and a prime power in
    -- the upper half `(d/2, d]` of `[c,d]` is impossible too
    rcases lt_or_ge d (2 * c) with hlt2 | hge
    · have hpp : ∀ p k : ℕ, p.Prime → 0 < k → c ≤ p ^ k → p ^ k ≤ d → 2 * (p ^ k) ≤ d := by
        intro p k hp hk h1 h2'
        by_contra hcon
        push Not at hcon
        exact absurd hsum
          (no_two_block_solution_of_prime_pow a b c d p k n ha hab hbc h1 h2' hcon hp hk)
      rcases lt_or_ge b (2 * a) with hsmall | hbig
      · -- short first block: the two estimate regions, then residual 3
        by_cases hnd : 2 * (b - a) + 3 ≤ a
        · exact absurd hsum (no_solution_nondeep ha hab hsmall hbc hclt hlt hnd)
        · have hnd2 : 2 * (b - a) + 3 > a := Nat.lt_of_not_le hnd
          by_cases ha8 : 8 ≤ a
          · by_cases hc6 : 6 * (b - a) < c
            · exact absurd hsum (no_solution_wide ha8 hab hsmall hbc hclt hlt hc6)
            · have hc6' : c ≤ 6 * (b - a) := Nat.le_of_not_lt hc6
              have := h3 a b c d n ha hab hsmall hbc hclt hlt2 hpp hnd2 (Or.inr hc6') hlt hsum
              omega
          · have ha7 : a ≤ 7 := by omega
            have := h3 a b c d n ha hab hsmall hbc hclt hlt2 hpp hnd2 (Or.inl ha7) hlt hsum
            omega
      · have := h2 a b c d n ha hab hbig hbc hclt hlt2 hpp hlt hsum
        omega
    · exact absurd hsum (by
        intro h; exact no_two_block_solution_of_two_c_le_d a b c d n ha hab hbc hge h)

end OMA.R_Erdos288_erdos_288_R2_H2_R4
