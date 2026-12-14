import OMAReductions.R_Erdos288_erdos_288_R2
import Mathlib

-- Reduction Erdos288.erdos_288.R2.H2.R2 of step Erdos288.erdos_288.R2.H2
-- Credit: @MBimrose.
--
-- ## What is new compared with R1
--
-- `R1` split the target into the singleton residual `H1` (`c = d`) and the two-block residual
-- `H2` (`c < d`).  Here the two-block residual is cut down twice by an unconditional
-- nonexistence theorem, proved below with `import Mathlib` only:
--
--   * if a prime power `p^k` lies in `[c,d]` and in the upper half `2*p^k > d` of it, there is NO
--     solution at all, whatever the first block is;
--   * in particular there is none when `2*c <= d` (Bertrand supplies the prime power `p^1` with
--     `d/2 < p <= d`).
--
-- Hence every two-block instance of the target satisfies `d < 2*c` and has no prime power in the
-- upper half of its second block, so the residual `H2` below carries those two hypotheses:
-- strictly fewer instances, same conclusion, nothing strengthened.  In other words `H2` is
-- reduced to the case where the second block lies in the prime-power-free tail above the largest
-- prime power `<= d`.
--
-- ## Why the split is exact and not a weakening
--
-- Each hypothesis is an instance of the target (`d := c`, respectively `c < d` together with the
-- proved consequence `d < 2*c`), so the target implies both residuals, and `main` shows both
-- residuals together with the proved short-first-block case (`b < 2*a`, `c = d`, `B = 9`) give
-- the target back.  The `B = 9` estimate is Mathlib-only mathematics restated here because a
-- submitted file may not import another proof file of this repository: reuse is by copying,
-- never by import.

namespace OMA.R_Erdos288_erdos_288_R2_H2_R2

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

/-! ## The residual, in the target's own currency -/

/-! ## The residual, in the target's own currency -/
/-- **Residual 1** (the second block is the single term `1/c`): the `|I_2| = 1` case in the
long-first-block regime `2*a <= b`. -/
def H1 : Prop := ∃ B : ℕ, ∀ a b c n : ℕ, 1 ≤ a → a < b → 2 * a ≤ b → b < c →
  (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹ = ((n : ℕ) : ℚ) → b ≤ B

/-- **Residual 2** (both blocks non-degenerate, second block inside the doubling window
`d < 2*c` and carrying no prime power in its upper half): the two-block case with
`d - c < b - a`. -/
def H2 : Prop := ∃ B : ℕ, ∀ a b c d n : ℕ, 1 ≤ a → a ≤ b → b < c → c < d → d < 2 * c →
  (∀ p k : ℕ, p.Prime → 0 < k → c ≤ p ^ k → p ^ k ≤ d → 2 * (p ^ k) ≤ d) →
  d - c < b - a → (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹)
      + (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹) = ((n : ℕ) : ℚ) → b ≤ B

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R2.H2 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩
  refine ⟨B1 + B2 + 9, ?_⟩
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
    rcases lt_or_ge b (2 * a) with hsmall | hbig
    · have hb9 := singleton_small_le_nine a b c n ha hab hsmall hbc hsumS
      omega
    · have := h1 a b c n ha hab_lt hbig hbc hsumS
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
      have := h2 a b c d n ha hab hbc hclt hlt2 hpp hlt hsum
      omega
    · exact absurd hsum (by
        intro h; exact no_two_block_solution_of_two_c_le_d a b c d n ha hab hbc hge h)

end OMA.R_Erdos288_erdos_288_R2_H2_R2
