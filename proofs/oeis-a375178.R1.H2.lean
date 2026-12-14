import OMAReductions.R_oeis_a375178_R1

-- Step oeis-a375178.R1.H2: hypothesis H2 of reduction oeis-a375178.R1 = conjunct 2 of the root statement OMA.S_oeis_a375178.main.
-- The body below is the ACCEPTED root proof proofs/oeis-a375178.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_root_main_oeis_a375178); all credit for that proof goes to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).
import Mathlib

/-!
# Proof of OEIS A375178

-- Credit: Daniel Whorlow (@draonbioetl)

We prove both conjectures of Peter Bala for `a n = ∑_{k=0}^{n-1} C(n + k - 1, k)^3`:
1. For every prime `p >= 7`, `p ^ 5 ∣ a p - 1`.
2. For every prime `p >= 5` and `r >= 2`, `p ^ (3 * r + 3) ∣ a (p ^ r) - a (p ^ (r - 1))`.

Proof outline:
1. Elementary `p`-adic divisibility `PDiv p k q` in `ℚ`, together with linear and quadratic
   expansions of finite products `∏ (1 + f i)`.
2. Power-sum and harmonic congruences modulo powers of `p`:
   - `∑_{s ∈ U(e)} s^(-d) ≡ 0 (mod p^e)` for odd `d` by pairing `s ↔ p^e - s`;
   - `∑_{s ∈ U(e)} s^(-2) ≡ 0 (mod p^e)` for `p >= 5` by scaling by `2` on `(ZMod (p^e))ˣ`;
   - `∑_{s=1}^{p-1} s^(-4) ≡ 0 (mod p)` for `p >= 7` via a generator of `(ZMod p)ˣ`;
   - Wolstenholme congruences `H_{p-1} ≡ 0 (mod p^2)` (`p >= 5`), `∑ s^(-3) ≡ 0 (mod p^2)` (`p >= 7`),
     `∑ H_{k-1}/k^3 ≡ 0 (mod p)` (`p >= 7`), and `∑ H_{m-1}/m ≡ 0 (mod p)` (`p >= 5`).
3. Part 1 (`p >= 7`): using `C(p + k - 1, k) = (p / k) ∏_{j=1}^{k-1} (1 + p / j)` and expanding
   the cube modulo `p^5`, `a p - 1 ≡ p^3 ∑ k^(-3) + 3 p^4 ∑ H_{k-1}/k^3 ≡ 0 (mod p^5)`.
4. Part 2 (`p >= 5, r >= 2`): setting `N = p^r, M = p^(r-1)`, split `a N - a M = S_div + S_ndiv`
   by `p ∣ k` vs `¬ p ∣ k`, with exact factorizations via `P(u) = ∏_{1 <= t < p u, p ∤ t} (1 + N / t)`:
   - `S_ndiv`: factor out `p^(3r) C(M + u, u)^3`, prove `C(2M - 1 - u, M - 1 - u) ≡ C(M + u, u) (mod p^2)`
     and `C(M + u, u) ≡ 1 (mod p)`, and pair `(u, j) ↔ (M - 1 - u, p - j)` to obtain `p^(3r+3) ∣ S_ndiv`.
   - `S_div = ∑_{u=1}^{M-1} C(M + u - 1, u)^3 (P(u)^3 - 1)`: classify `u` by `v = v_p(u) <= r - 2`:
     * `v <= r - 4`: each term individually satisfies `v_p >= 4r - 1 - v >= 3r + 3`;
     * `v = r - 3`: pairing `u` with `M - u` lifts each pair to `v_p >= 3r + 3`;
     * `v = r - 2` (`u = m p^(r-2)`): expanding `P(u) - 1` to `N E_1(u) + N^2 E_2(u)` and
       `C(M + u - 1, u) ≡ (p / m) (1 + p H_{m-1}) (mod p^3)` reduces the sum over `1 <= m < p`
       to `H_{p-1} ≡ 0 (mod p^2)`, `∑ H_{m-1}/m ≡ 0 (mod p)`, `∑ m^(-2) ≡ 0 (mod p)`, and `∑ m ≡ 0 (mod p)`.
-/

open scoped BigOperators
open Finset

namespace OMA_A375178

-- ============================================================
-- Step 1: p-divisibility in ℚ and finite product expansions
-- ============================================================

private def PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Nat.Coprime b p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

private lemma PDiv.zero (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.intCast (p : ℕ) (a : ℤ) : PDiv p 0 (a : ℚ) :=
  ⟨a, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.pow_p (p k : ℕ) : PDiv p k ((p : ℚ) ^ k) :=
  ⟨1, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.p (p : ℕ) : PDiv p 1 (p : ℚ) := by
  simpa using PDiv.pow_p p 1

private lemma PDiv.of_int_eq {p : ℕ} {q : ℚ} (a : ℤ) (h : q = (a : ℚ)) : PDiv p 0 q :=
  h ▸ PDiv.intCast p a

private lemma PDiv.natCast_pow_p (p k : ℕ) : PDiv p k (((p ^ k : ℕ) : ℚ)) := by
  simpa [Nat.cast_pow] using PDiv.pow_p p k

private lemma PDiv.intCast_pow_dvd {p k : ℕ} {n : ℤ} (hd : ((p : ℤ) ^ k) ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨m, 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma PDiv.natCast_pow_dvd {p k n : ℕ} (hd : p ^ k ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨(m : ℤ), 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma PDiv.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : PDiv p k₂ q) (hle : k₁ ≤ k₂) : PDiv p k₁ q := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb, ?_⟩
  push_cast
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

private lemma PDiv.neg {p k : ℕ} {q : ℚ} (h : PDiv p k q) : PDiv p k (-q) := by
  rcases h with ⟨a, b, hb, rfl⟩
  exact ⟨-a, b, hb, by push_cast; ring⟩

private lemma PDiv.add {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by
    intro h0; have : b₁ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₁)
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by
    intro h0; have : b₂ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₂)
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; field_simp [hb₁0, hb₂0]

private lemma PDiv.sub {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add hp h₂.neg

private lemma PDiv.mul {p k₁ k₂ : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k₁ q₁) (h₂ : PDiv p k₂ q₂) : PDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; rw [pow_add]; ring

private lemma PDiv.mul_zero {p k : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k q₁) (h₂ : PDiv p 0 q₂) : PDiv p k (q₁ * q₂) := by
  simpa using h₁.mul h₂

private lemma PDiv.zero_mul {p k : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p 0 q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ * q₂) := by
  simpa using h₁.mul h₂

private lemma PDiv.pow {p k : ℕ} {q : ℚ} (h : PDiv p k q) : ∀ n : ℕ, PDiv p (n * k) (q ^ n)
  | 0 => by simpa using PDiv.intCast p 1
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (h.pow n).mul h

private lemma PDiv.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p k (f i)) : PDiv p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma PDiv.prod_zero {ι : Type*} {p : ℕ} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p 0 (f i)) : PDiv p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PDiv.intCast p 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_zero
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : Nat.Coprime d p) :
    PDiv p k (q / (d : ℚ)) := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  push_cast; ring

private lemma PDiv.inv_nat_coprime {p d : ℕ} (hd : Nat.Coprime d p) : PDiv p 0 ((d : ℚ)⁻¹) := by
  have h1 : PDiv p 0 ((1 : ℚ) / (d : ℚ)) := (PDiv.intCast p 1).div_nat_coprime hd
  simpa [one_div] using h1

private lemma PDiv.of_mul_nat_coprime {p k d : ℕ} {q : ℚ} (hd0 : d ≠ 0)
    (hd : Nat.Coprime d p) (h : PDiv p k ((d : ℚ) * q)) : PDiv p k q := by
  have hdiv := h.div_nat_coprime hd
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have heq : (d : ℚ) * q / (d : ℚ) = q := by field_simp [hdq]
  rwa [heq] at hdiv

private lemma PDiv.cancel_p_pow {p k m : ℕ} {q : ℚ} (hp : p.Prime)
    (h : PDiv p (k + m) ((p : ℚ) ^ m * q)) : PDiv p k q := by
  rcases h with ⟨a, b, hb, heq⟩
  have hp0 : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨a, b, hb, ?_⟩
  apply mul_left_cancel₀ hp0
  rw [heq, pow_add]
  ring

private lemma PDiv.int_dvd_of_pdiv {p k : ℕ} {n : ℤ} (hp : p.Prime) (h : PDiv p k (n : ℚ)) :
    ((p : ℤ) ^ k) ∣ n := by
  rcases h with ⟨a, b, hb, heq⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb)
  have hq : (n : ℚ) * (b : ℚ) = (a : ℚ) * (p : ℚ) ^ k := by
    rw [heq]; field_simp [hb0]
  have hz : n * (b : ℤ) = a * (p : ℤ) ^ k := by exact_mod_cast hq
  have hdvd : ((p : ℤ) ^ k) ∣ (b : ℤ) * n := ⟨a, by linarith⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have : Nat.Coprime (p ^ k) b := (hb.symm).pow_left k
    exact_mod_cast this.isCoprime
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma PDiv.prod_sub_prod {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι)
    (f g : ι → ℚ) (hf : ∀ i ∈ s, PDiv p 0 (f i)) (hg : ∀ i ∈ s, PDiv p 0 (g i))
    (hfg : ∀ i ∈ s, PDiv p k (f i - g i)) :
    PDiv p k ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hrew : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by ring
    rw [hrew]
    have h1 : PDiv p k ((f a - g a) * ∏ i ∈ s, f i) :=
      (hfg a (Finset.mem_insert_self a s)).mul_zero
        (PDiv.prod_zero s f fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h2 : PDiv p k (g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)) :=
      (hg a (Finset.mem_insert_self a s)).zero_mul
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hg i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
    exact h1.add hp h2

private lemma prod_one_add_sub_one {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := by
  have h1 : ∀ i ∈ s, PDiv p 0 (1 + f i) := fun i hi =>
    (PDiv.intCast p 1).add hp ((hf i hi).mono (Nat.zero_le k))
  have h2 : ∀ i ∈ s, PDiv p 0 (1 : ℚ) := fun _ _ => PDiv.intCast p 1
  have h3 : ∀ i ∈ s, PDiv p k ((1 + f i) - 1) := fun i hi => by simpa using hf i hi
  simpa using PDiv.prod_sub_prod hp s (fun i => 1 + f i) (fun _ => 1) h1 h2 h3

private lemma prod_one_add_sub_linear {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (2 * k) ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p (2 * k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : PDiv p k (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hprod_sub : PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := prod_one_add_sub_one hp s f hfs
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) + f a * ((∏ i ∈ s, (1 + f i)) - 1) := by ring
    rw [hrew]
    have hmul : PDiv p (2 * k) (f a * ((∏ i ∈ s, (1 + f i)) - 1)) := by
      simpa [two_mul] using hfa.mul hprod_sub
    exact hih.add hp hmul

private lemma prod_one_add_sub_quad {ι : Type*} {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (3 * k) ((∏ i ∈ s, (1 + f i)) - 1 - (∑ i ∈ s, f i) -
      ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, (f i) ^ 2) / 2) := by
  classical
  have _ := hp3
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p (3 * k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : PDiv p k (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hlin := prod_one_add_sub_linear hp s f hfs
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) -
        ((f a + ∑ i ∈ s, f i) ^ 2 - (f a ^ 2 + ∑ i ∈ s, f i ^ 2)) / 2 =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i -
          ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) / 2) +
        f a * ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by ring
    rw [hrew]
    have hmul : PDiv p (3 * k) (f a * ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i)) := by
      have hm := hfa.mul hlin
      rwa [show k + 2 * k = 3 * k by omega] at hm
    exact hih.add hp hmul

private lemma coprime_of_not_dvd {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) : Nat.Coprime n p :=
  (hp.coprime_iff_not_dvd.mpr h).symm

private lemma coprime_two_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 2 p :=
  coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)

private lemma coprime_three_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 3 p :=
  coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)

-- ============================================================
-- Step 2: Coprime index sets, bijections, and power-sum congruences
-- ============================================================

private def USet (p m e : ℕ) : Finset ℕ :=
  (Finset.range (m * p ^ e)).filter (fun t => ¬ p ∣ t)

private lemma mem_USet {p m e t : ℕ} : t ∈ USet p m e ↔ t < m * p ^ e ∧ ¬ p ∣ t := by
  simp [USet]

private lemma pos_of_mem_USet {p m e t : ℕ} (ht : t ∈ USet p m e) : 1 ≤ t := by
  have h := (mem_USet.mp ht).2
  by_contra h0
  have ht0 : t = 0 := by omega
  subst ht0
  exact h (dvd_zero p)

private lemma USet_one_eq_Ico {p : ℕ} (_hp : p.Prime) :
    USet p 1 1 = Finset.Ico 1 p := by
  ext t
  simp only [USet, one_mul, pow_one, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨ht, hnd⟩
    refine ⟨?_, ht⟩
    by_contra h0
    have : t = 0 := by omega
    subst this
    exact hnd (dvd_zero p)
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun hd => ?_⟩
    have := Nat.le_of_dvd (by omega) hd
    omega

private lemma sum_USet_split_blocks {R : Type*} [AddCommMonoid R] (p m e : ℕ) (he : 1 ≤ e)
    (f : ℕ → R) :
    (∑ t ∈ USet p m e, f t) =
      ∑ q ∈ Finset.range m, ∑ s ∈ USet p 1 e, f (q * p ^ e + s) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun t _ => (t / p ^ e, t % p ^ e)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_USet] at ht
    rw [Finset.mem_product, Finset.mem_range, mem_USet, one_mul]
    have hpe : 0 < p ^ e := by
      by_contra h0
      have : p ^ e = 0 := by omega
      rw [this, mul_zero] at ht
      omega
    refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht.1), Nat.mod_lt t hpe, ?_⟩
    intro hd
    have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hdiv : t = p ^ e * (t / p ^ e) + t % p ^ e := (Nat.div_add_mod t (p ^ e)).symm
    exact ht.2 (by rw [hdiv]; exact dvd_add (dvd_mul_of_dvd_left hpe_dvd _) hd)
  · intro a _ b _ hab
    have h1 : a / p ^ e = b / p ^ e := congrArg Prod.fst hab
    have h2 : a % p ^ e = b % p ^ e := congrArg Prod.snd hab
    rw [← Nat.div_add_mod a (p ^ e), ← Nat.div_add_mod b (p ^ e), h1, h2]
  · intro ⟨q, s⟩ hqs
    rw [Finset.mem_product, Finset.mem_range, mem_USet, one_mul] at hqs
    refine ⟨q * p ^ e + s, ?_, ?_⟩
    · rw [mem_USet]
      refine ⟨?_, ?_⟩
      · calc q * p ^ e + s < q * p ^ e + p ^ e := by omega
          _ = (q + 1) * p ^ e := by ring
          _ ≤ m * p ^ e := Nat.mul_le_mul_right _ (by omega)
      · intro hd
        have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
        have hmul : p ∣ q * p ^ e := dvd_mul_of_dvd_right hpe_dvd q
        exact hqs.2.2 ((Nat.dvd_add_right hmul).mp hd)
    · have hpe : 0 < p ^ e := by omega
      ext
      · dsimp
        rw [mul_comm q (p ^ e), Nat.mul_add_div hpe, Nat.div_eq_of_lt hqs.2.1, add_zero]
      · dsimp
        rw [mul_comm q (p ^ e), Nat.mul_add_mod, Nat.mod_eq_of_lt hqs.2.1]
  · intro t _
    dsimp
    rw [mul_comm (t / p ^ e) (p ^ e), Nat.div_add_mod]

private lemma prod_USet_split_p {R : Type*} [CommMonoid R] (p u : ℕ) (hp : p.Prime)
    (f : ℕ → R) :
    (∏ t ∈ USet p u 1, f t) =
      ∏ i ∈ Finset.range u, ∏ j ∈ Finset.Ico 1 p, f (p * i + j) := by
  rw [← Finset.prod_product']
  refine Finset.prod_bij (fun t _ => (t / p, t % p)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_USet, pow_one] at ht
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    have hp0 : 0 < p := hp.pos
    refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht.1), ?_, Nat.mod_lt t hp0⟩
    by_contra h0
    have hmod0 : t % p = 0 := by omega
    exact ht.2 (Nat.dvd_of_mod_eq_zero hmod0)
  · intro a _ b _ hab
    have h1 : a / p = b / p := congrArg Prod.fst hab
    have h2 : a % p = b % p := congrArg Prod.snd hab
    rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
  · intro ⟨i, j⟩ hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hij
    refine ⟨p * i + j, ?_, ?_⟩
    · rw [mem_USet, pow_one]
      refine ⟨?_, ?_⟩
      · calc p * i + j < p * i + p := by omega
          _ = (i + 1) * p := by ring
          _ ≤ u * p := Nat.mul_le_mul_right _ (by omega)
      · intro hd
        have hd' : p ∣ j := (Nat.dvd_add_right (dvd_mul_right p i)).mp hd
        have := Nat.le_of_dvd (by omega) hd'
        omega
    · ext
      · dsimp
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hij.2.2, add_zero]
      · dsimp
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hij.2.2]
  · intro t _
    dsimp
    rw [Nat.div_add_mod]

private lemma sum_USet_inv_pow_odd {p m e d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hd : Odd d) :
    PDiv p e (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) := by
  have hpair : (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) =
      ∑ t ∈ USet p m e, (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d := by
    refine Finset.sum_bij (fun t _ => m * p ^ e - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨by have := pos_of_mem_USet (mem_USet.mpr ht); omega, fun hsub => ht.2 ?_⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro a ha b hb hab
      rw [mem_USet] at ha hb
      omega
    · intro t ht
      rw [mem_USet] at ht
      have ht1 := pos_of_mem_USet (mem_USet.mpr ht)
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨m * p ^ e - t, mem_USet.mpr ⟨by omega, fun hsub => ht.2 ?_⟩, by omega⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro t ht
      rw [mem_USet] at ht
      have hsub : m * p ^ e - (m * p ^ e - t) = t := Nat.sub_sub_self (by omega)
      rw [hsub]
  have h2 : (2 : ℚ) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) =
      ∑ t ∈ USet p m e, (((t : ℚ)⁻¹) ^ d + (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d) := by
    rw [two_mul, Finset.sum_add_distrib]
    congr 1
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  rw [Nat.cast_ofNat, h2]
  apply PDiv.sum hp
  intro t ht
  have htm := mem_USet.mp ht
  have hcop_t : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
  have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
  have hnd_sub : ¬ p ∣ (m * p ^ e - t) := by
    intro hsub
    have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
    exact htm.2 ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd))
  have hcop_sub : Nat.Coprime (m * p ^ e - t) p := coprime_of_not_dvd hp hnd_sub
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
  have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ((t : ℚ)⁻¹) ^ d + (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d =
      (((m * p ^ e - t : ℕ) : ℚ) ^ d + (t : ℚ) ^ d) /
        (((t ^ d * (m * p ^ e - t) ^ d : ℕ) : ℚ)) := by
    rw [inv_pow, inv_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    field_simp [ht0, hsub0]
  rw [hrew]
  have hdvd_nat : (m * p ^ e : ℤ) ∣ ((m * p ^ e - t : ℕ) : ℤ) ^ d + (t : ℤ) ^ d := by
    have hsum : ((m * p ^ e - t : ℕ) : ℤ) + (t : ℤ) = (m * p ^ e : ℤ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : t ≤ m * p ^ e)
    rw [← hsum]
    exact hd.add_dvd_pow_add_pow _ _
  have hpe_dvd_z : ((p : ℤ) ^ e) ∣ ((m * p ^ e - t : ℕ) : ℤ) ^ d + (t : ℤ) ^ d :=
    dvd_trans ⟨(m : ℤ), by ring⟩ hdvd_nat
  have hnum : PDiv p e ((((m * p ^ e - t : ℕ) : ℚ) ^ d + (t : ℚ) ^ d)) := by
    have := PDiv.intCast_pow_dvd hpe_dvd_z
    simpa using this
  exact hnum.div_nat_coprime ((hcop_t.pow_left d).mul_left (hcop_sub.pow_left d))

private lemma sum_USet_inv_pow_zmod {p e d : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)]
    (hz : (∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d)) = 0) :
    PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ d) := by
  let S := USet p 1 e
  let D : ℕ := ∏ s ∈ S, s ^ d
  have hcop_s : ∀ s ∈ S, Nat.Coprime s p := fun s hs => coprime_of_not_dvd hp (mem_USet.mp hs).2
  have hcop_D : Nat.Coprime D p := by
    change Nat.Coprime (∏ s ∈ S, s ^ d) p
    exact Nat.Coprime.prod_left fun s hs => (hcop_s s hs).pow_left d
  have hD_pos : ∀ s ∈ S, s ^ d ∣ D := fun s hs => Finset.dvd_prod_of_mem _ hs
  let A : ℕ := ∑ s ∈ S, D / s ^ d
  have hsum_eq : (∑ s ∈ S, ((s : ℚ)⁻¹) ^ d) = (A : ℚ) / (D : ℚ) := by
    have hD0 : (D : ℚ) ≠ 0 := by
      intro h0
      have : D = 0 := by exact_mod_cast h0
      rw [this] at hcop_D
      exact hp.ne_one (by simpa using hcop_D)
    rw [eq_div_iff hD0, Finset.sum_mul]
    simp only [A, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hmul : (D / s ^ d) * s ^ d = D := Nat.div_mul_cancel (hD_pos s hs)
    have hmulq : ((D / s ^ d : ℕ) : ℚ) * (s : ℚ) ^ d = (D : ℚ) := by exact_mod_cast hmul
    rw [inv_pow, ← hmulq]
    field_simp [hs0]
  rw [hsum_eq]
  have hA_zmod : (A : ZMod (p ^ e)) = 0 := by
    have hbij : (A : ZMod (p ^ e)) =
        (D : ZMod (p ^ e)) *
          ∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d) := by
      rw [Finset.mul_sum]
      simp only [A, Nat.cast_sum]
      refine Finset.sum_bij (fun s hs =>
          ZMod.unitOfCoprime s ((hcop_s s hs).pow_right e)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have hval : (a : ZMod (p ^ e)) = (b : ZMod (p ^ e)) := by
          have := congrArg Units.val hab
          simpa [ZMod.coe_unitOfCoprime] using this
        have ha_lt : a < p ^ e := by simpa [S, USet] using (mem_USet.mp ha).1
        have hb_lt : b < p ^ e := by simpa [S, USet] using (mem_USet.mp hb).1
        have hmod : a % p ^ e = b % p ^ e := by
          have := (ZMod.natCast_eq_natCast_iff' a b (p ^ e)).mp hval
          exact this
        rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
      · intro u _
        let s : ℕ := (u : ZMod (p ^ e)).val
        have hs_lt : s < p ^ e := ZMod.val_lt _
        have hs_cast : (s : ZMod (p ^ e)) = (u : ZMod (p ^ e)) := ZMod.natCast_zmod_val _
        have hs_cop : Nat.Coprime s (p ^ e) := by
          have h1 : IsUnit (s : ZMod (p ^ e)) := by rw [hs_cast]; exact u.isUnit
          rwa [ZMod.isUnit_iff_coprime] at h1
        have hs_nd : ¬ p ∣ s := by
          intro hd
          have h1 : p ∣ Nat.gcd s (p ^ e) := Nat.dvd_gcd hd (dvd_pow_self p (by omega))
          rw [hs_cop.gcd_eq_one] at h1
          exact hp.not_dvd_one h1
        refine ⟨s, mem_USet.mpr ⟨by simpa using hs_lt, hs_nd⟩, ?_⟩
        ext
        simp [ZMod.coe_unitOfCoprime, hs_cast]
      · intro s hs
        set u : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime s ((hcop_s s hs).pow_right e)
        have hu_val : (u : ZMod (p ^ e)) = (s : ZMod (p ^ e)) := ZMod.coe_unitOfCoprime _ _
        have hmul_nat : (D / s ^ d) * s ^ d = D := Nat.div_mul_cancel (hD_pos s hs)
        have hmul_z : ((D / s ^ d : ℕ) : ZMod (p ^ e)) * (u : ZMod (p ^ e)) ^ d =
            (D : ZMod (p ^ e)) := by
          rw [hu_val]
          have hcast : (((D / s ^ d) * s ^ d : ℕ) : ZMod (p ^ e)) = (D : ZMod (p ^ e)) := by
            rw [hmul_nat]
          simpa [Nat.cast_mul, Nat.cast_pow] using hcast
        calc ((D / s ^ d : ℕ) : ZMod (p ^ e))
            = ((D / s ^ d : ℕ) : ZMod (p ^ e)) * ((u : ZMod (p ^ e)) ^ d *
                ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d) := by
                rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, mul_one]
          _ = (((D / s ^ d : ℕ) : ZMod (p ^ e)) * (u : ZMod (p ^ e)) ^ d) *
                ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d := by ring
          _ = (D : ZMod (p ^ e)) * ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d := by
                rw [hmul_z]
    rw [hbij, hz, mul_zero]
  have hdvd : p ^ e ∣ A := (ZMod.natCast_eq_zero_iff A (p ^ e)).mp hA_zmod
  exact (PDiv.natCast_pow_dvd hdvd).div_nat_coprime hcop_D

private lemma sum_USet_inv_sq {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2) := by
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  apply sum_USet_inv_pow_zmod hp he
  have hcop2 : Nat.Coprime 2 (p ^ e) := (coprime_two_of_ge_five hp hp5).pow_right e
  have hcop3 : Nat.Coprime 3 (p ^ e) := (coprime_three_of_ge_five hp hp5).pow_right e
  let u2 : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime 2 hcop2
  let u3 : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime 3 hcop3
  set S : ZMod (p ^ e) :=
    ∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 2)
  have hshift : ((u2 : ZMod (p ^ e)) ^ 2) * S = S := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => u2⁻¹ * u) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by exact mul_left_cancel h)
      (fun u _ => ⟨u2 * u, Finset.mem_univ _, by group⟩) ?_
    intro u _
    rw [mul_inv_rev, inv_inv, Units.val_mul, mul_pow, mul_comm]
  have h4 : (u2 : ZMod (p ^ e)) ^ 2 = (4 : ZMod (p ^ e)) := by
    have : (u2 : ZMod (p ^ e)) = (2 : ZMod (p ^ e)) := by
      simp [u2]
    rw [this]; norm_num
  have h3S : (u3 : ZMod (p ^ e)) * S = 0 := by
    have hu3 : (u3 : ZMod (p ^ e)) = (3 : ZMod (p ^ e)) := by
      simp [u3]
    rw [hu3]
    rw [h4] at hshift
    have : (4 : ZMod (p ^ e)) * S - 1 * S = 0 := by rw [hshift, one_mul, sub_self]
    have h3 : ((4 : ZMod (p ^ e)) - 1) * S = 0 := by linear_combination this
    norm_num at h3
    exact h3
  have := congrArg (fun x => ((u3⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * x) h3S
  simpa [← mul_assoc, ← Units.val_mul] using this

private lemma sum_inv_pow4_mod_p {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    PDiv p 1 (∑ s ∈ USet p 1 1, ((s : ℚ)⁻¹) ^ 4) := by
  have : NeZero (p ^ 1) := ⟨(pow_pos hp.pos 1).ne'⟩
  apply sum_USet_inv_pow_zmod hp (le_refl 1)
  suffices h : ∀ k : ℕ, p = k → ∀ [NeZero k],
      (∑ u : (ZMod k)ˣ, (((u⁻¹ : (ZMod k)ˣ) : ZMod k) ^ 4)) = 0 from h (p ^ 1) (pow_one p).symm
  rintro _ rfl _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set S : ZMod p := ∑ u : (ZMod p)ˣ, (((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 4)
  have hshift : ((g : ZMod p) ^ 4) * S = S := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => g⁻¹ * u) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => mul_left_cancel h)
      (fun u _ => ⟨g * u, Finset.mem_univ _, by group⟩) ?_
    intro u _
    rw [mul_inv_rev, inv_inv, Units.val_mul, mul_pow, mul_comm]
  have hg4_ne : (g : ZMod p) ^ 4 ≠ 1 := by
    intro h1
    have hu1 : g ^ 4 = 1 := by ext; simpa using h1
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one hu1
    rw [hord] at hdvd
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hsub : ((g : ZMod p) ^ 4 - 1) * S = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg4_ne)

private lemma wolstenholme_H1 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 2 (∑ s ∈ Finset.Ico 1 p, (s : ℚ)⁻¹) := by
  have hpair : (∑ s ∈ Finset.Ico 1 p, (s : ℚ)⁻¹) =
      ∑ s ∈ Finset.Ico 1 p, ((p - s : ℕ) : ℚ)⁻¹ := by
    refine Finset.sum_bij (fun s _ => p - s)
      (fun s hs => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega))
      (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
      (fun s hs => ⟨p - s, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega), by
        rw [Finset.mem_Ico] at hs; omega⟩)
      (fun s hs => by rw [Finset.mem_Ico] at hs; rw [Nat.sub_sub_self (by omega)])
  have h2 : (2 : ℚ) * (∑ s ∈ Finset.Ico 1 p, (s : ℚ)⁻¹) =
      (p : ℚ) * ∑ s ∈ Finset.Ico 1 p, ((s : ℚ) * ((p - s : ℕ) : ℚ))⁻¹ := by
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : ((p - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((p - s : ℕ) : ℚ) + (s : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : s ≤ p)
    field_simp [hs0, hps0]
    linarith
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  rw [Nat.cast_ofNat, h2]
  have hsq : PDiv p 1 (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 2) := by
    rw [← USet_one_eq_Ico hp]
    exact sum_USet_inv_sq hp hp5 (le_refl 1)
  have hdiff : PDiv p 1 ((∑ s ∈ Finset.Ico 1 p, ((s : ℚ) * ((p - s : ℕ) : ℚ))⁻¹) +
      ∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro s hs
    rw [Finset.mem_Ico] at hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : ((p - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((p - s : ℕ) : ℚ) + (s : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : s ≤ p)
    have hrew : ((s : ℚ) * ((p - s : ℕ) : ℚ))⁻¹ + ((s : ℚ)⁻¹) ^ 2 =
        (p : ℚ) / (((s ^ 2 * (p - s) : ℕ) : ℚ)) := by
      push_cast
      field_simp [hs0, hps0]
      nlinarith
    rw [hrew]
    have hcs : Nat.Coprime s p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hcps : Nat.Coprime (p - s) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    exact (PDiv.p p).div_nat_coprime ((hcs.pow_left 2).mul_left hcps)
  have hsum1 : PDiv p 1 (∑ s ∈ Finset.Ico 1 p, ((s : ℚ) * ((p - s : ℕ) : ℚ))⁻¹) := by
    have := hdiff.sub hp hsq
    simpa using this
  have hp1 : PDiv p 1 (p : ℚ) := PDiv.p p
  simpa using hp1.mul hsum1

private lemma wolstenholme_H3 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    PDiv p 2 (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 3) := by
  have hp5 : 5 ≤ p := by omega
  have hpair : (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 3) =
      ∑ s ∈ Finset.Ico 1 p, (((p - s : ℕ) : ℚ)⁻¹) ^ 3 := by
    refine Finset.sum_bij (fun s _ => p - s)
      (fun s hs => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega))
      (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
      (fun s hs => ⟨p - s, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega), by
        rw [Finset.mem_Ico] at hs; omega⟩)
      (fun s hs => by rw [Finset.mem_Ico] at hs; rw [Nat.sub_sub_self (by omega)])
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  have h2 : (2 : ℚ) * (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 3) =
      (p : ℚ) * ∑ s ∈ Finset.Ico 1 p,
        (((p : ℚ) ^ 2 - 3 * (p : ℚ) * (s : ℚ) + 3 * (s : ℚ) ^ 2) /
          (((s ^ 3 * (p - s) ^ 3 : ℕ) : ℚ))) := by
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : ((p - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((p - s : ℕ) : ℚ) = (p : ℚ) - (s : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : s ≤ p)
    push_cast
    field_simp [hs0, hps0]
    rw [hsub]; ring
  rw [Nat.cast_ofNat, h2]
  have h4 : PDiv p 1 (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 4) := by
    rw [← USet_one_eq_Ico hp]
    exact sum_inv_pow4_mod_p hp hp7
  have hdiff : PDiv p 1
      ((∑ s ∈ Finset.Ico 1 p,
          (((p : ℚ) ^ 2 - 3 * (p : ℚ) * (s : ℚ) + 3 * (s : ℚ) ^ 2) /
            (((s ^ 3 * (p - s) ^ 3 : ℕ) : ℚ)))) +
        3 * ∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 4) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro s hs
    rw [Finset.mem_Ico] at hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : ((p - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((p - s : ℕ) : ℚ) = (p : ℚ) - (s : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : s ≤ p)
    have hrew : (((p : ℚ) ^ 2 - 3 * (p : ℚ) * (s : ℚ) + 3 * (s : ℚ) ^ 2) /
          (((s ^ 3 * (p - s) ^ 3 : ℕ) : ℚ))) + 3 * ((s : ℚ)⁻¹) ^ 4 =
        (p : ℚ) * (3 * (p : ℚ) ^ 2 - 8 * (p : ℚ) * (s : ℚ) + 6 * (s : ℚ) ^ 2) /
          (((s ^ 4 * (p - s) ^ 3 : ℕ) : ℚ)) := by
      push_cast
      field_simp [hs0, hps0]
      rw [hsub]; ring
    rw [hrew]
    have hcs : Nat.Coprime s p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hcps : Nat.Coprime (p - s) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hnum : PDiv p 1 ((p : ℚ) * (3 * (p : ℚ) ^ 2 - 8 * (p : ℚ) * (s : ℚ) + 6 * (s : ℚ) ^ 2)) := by
      have hp1 : PDiv p 1 (p : ℚ) := PDiv.p p
      have hpoly : PDiv p 0 (3 * (p : ℚ) ^ 2 - 8 * (p : ℚ) * (s : ℚ) + 6 * (s : ℚ) ^ 2) :=
        PDiv.of_int_eq (3 * (p : ℤ) ^ 2 - 8 * (p : ℤ) * (s : ℤ) + 6 * (s : ℤ) ^ 2) (by push_cast; ring)
      exact hp1.mul_zero hpoly
    exact hnum.div_nat_coprime ((hcs.pow_left 4).mul_left (hcps.pow_left 3))
  have hsum1 : PDiv p 1 (∑ s ∈ Finset.Ico 1 p,
      (((p : ℚ) ^ 2 - 3 * (p : ℚ) * (s : ℚ) + 3 * (s : ℚ) ^ 2) /
        (((s ^ 3 * (p - s) ^ 3 : ℕ) : ℚ)))) := by
    have h34 : PDiv p 1 (3 * ∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 4) :=
      (PDiv.intCast p 3).zero_mul h4
    simpa using hdiff.sub hp h34
  have hp1 : PDiv p 1 (p : ℚ) := PDiv.p p
  simpa using hp1.mul hsum1

private lemma two_mul_sum_Ico_triangular (f : ℕ → ℚ) (n : ℕ) :
    2 * (∑ m ∈ Finset.Ico 1 n, f m * (∑ j ∈ Finset.Ico 1 m, f j)) =
      (∑ m ∈ Finset.Ico 1 n, f m) ^ 2 - ∑ m ∈ Finset.Ico 1 n, (f m) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1),
          Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1),
          Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
      linear_combination ih

private lemma sum_H_div_self {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 1 (∑ m ∈ Finset.Ico 1 p, (∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹) / (m : ℚ)) := by
  have hrew : (∑ m ∈ Finset.Ico 1 p, (∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹) / (m : ℚ)) =
      ∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹ * (∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹) := by
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hrew]
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  rw [Nat.cast_ofNat, two_mul_sum_Ico_triangular (fun j => (j : ℚ)⁻¹) p]
  have hH1 : PDiv p 1 (∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹) :=
    (wolstenholme_H1 hp hp5).mono (by omega)
  have hH2 : PDiv p 1 (∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 2) := by
    rw [← USet_one_eq_Ico hp]
    exact sum_USet_inv_sq hp hp5 (le_refl 1)
  exact ((hH1.pow 2).mono (by omega)).sub hp hH2

private lemma sum_H_div_cube {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    PDiv p 1 (∑ k ∈ Finset.Ico 1 p, (∑ j ∈ Finset.Ico 1 k, (j : ℚ)⁻¹) / ((k : ℚ) ^ 3)) := by
  have hp5 : 5 ≤ p := by omega
  let H : ℕ → ℚ := fun k => ∑ j ∈ Finset.Ico 1 k, (j : ℚ)⁻¹
  have hH_symm : ∀ k ∈ Finset.Ico 1 p, PDiv p 1 (H (p - k) - (H k + (k : ℚ)⁻¹)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hsplit : H p = H (p - k) + ∑ j ∈ Finset.Ico (p - k) p, (j : ℚ)⁻¹ := by
      simp only [H]
      exact (Finset.sum_Ico_consecutive (fun j => (j : ℚ)⁻¹) (by omega) (by omega)).symm
    have htail : (∑ j ∈ Finset.Ico (p - k) p, (j : ℚ)⁻¹) =
        ∑ i ∈ Finset.Ico 1 (k + 1), ((p - i : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_bij (fun j _ => p - j)
        (fun j hj => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega))
        (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
        (fun i hi => ⟨p - i, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hi; omega), by
          rw [Finset.mem_Ico] at hi; omega⟩)
        (fun j hj => by rw [Finset.mem_Ico] at hj; congr 2; omega)
    have hHk1 : H k + (k : ℚ)⁻¹ = ∑ i ∈ Finset.Ico 1 (k + 1), (i : ℚ)⁻¹ := by
      simp only [H]
      exact (Finset.sum_Ico_succ_top (by omega : 1 ≤ k) (fun i => (i : ℚ)⁻¹)).symm
    have hrew : H (p - k) - (H k + (k : ℚ)⁻¹) =
        H p - ∑ i ∈ Finset.Ico 1 (k + 1), (((p - i : ℕ) : ℚ)⁻¹ + (i : ℚ)⁻¹) := by
      rw [hHk1, Finset.sum_add_distrib, ← htail]
      linarith
    rw [hrew]
    have hHp : PDiv p 1 (H p) := (wolstenholme_H1 hp hp5).mono (by omega)
    refine hHp.sub hp (PDiv.sum hp _ _ fun i hi => ?_)
    rw [Finset.mem_Ico] at hi
    have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi0 : ((p - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((p - i : ℕ) : ℚ) + (i : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : i ≤ p)
    have heq : ((p - i : ℕ) : ℚ)⁻¹ + (i : ℚ)⁻¹ = (p : ℚ) / (((i * (p - i) : ℕ) : ℚ)) := by
      push_cast; field_simp [hi0, hpi0]; linarith
    rw [heq]
    have hci : Nat.Coprime i p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hcpi : Nat.Coprime (p - i) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    exact (PDiv.p p).div_nat_coprime (hci.mul_left hcpi)
  have hpair : (∑ k ∈ Finset.Ico 1 p, H k / ((k : ℚ) ^ 3)) =
      ∑ k ∈ Finset.Ico 1 p, H (p - k) / (((p - k : ℕ) : ℚ) ^ 3) := by
    refine Finset.sum_bij (fun k _ => p - k)
      (fun k hk => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega))
      (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
      (fun k hk => ⟨p - k, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega), by
        rw [Finset.mem_Ico] at hk; omega⟩)
      (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Nat.sub_sub_self (by omega)])
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  have h2 : (2 : ℚ) * (∑ k ∈ Finset.Ico 1 p, H k / ((k : ℚ) ^ 3)) =
      ∑ k ∈ Finset.Ico 1 p, (H k / ((k : ℚ) ^ 3) + H (p - k) / (((p - k : ℕ) : ℚ) ^ 3)) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
  rw [Nat.cast_ofNat, h2]
  have h4 : PDiv p 1 (∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) ^ 4) := by
    rw [← USet_one_eq_Ico hp]
    exact sum_inv_pow4_mod_p hp hp7
  have htot : PDiv p 1 ((∑ k ∈ Finset.Ico 1 p,
      (H k / ((k : ℚ) ^ 3) + H (p - k) / (((p - k : ℕ) : ℚ) ^ 3))) +
      ∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) ^ 4) := by
    rw [← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro k hk
    have hkm := Finset.mem_Ico.mp hk
    have hck : Nat.Coprime k p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hcpk : Nat.Coprime (p - k) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpk0 : ((p - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((p - k : ℕ) : ℚ) = (p : ℚ) - (k : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : k ≤ p)
    have hcube_inv : PDiv p 1 ((((p - k : ℕ) : ℚ) ^ 3)⁻¹ + ((k : ℚ) ^ 3)⁻¹) := by
      have heq : (((p - k : ℕ) : ℚ) ^ 3)⁻¹ + ((k : ℚ) ^ 3)⁻¹ =
          (p : ℚ) * ((p : ℚ) ^ 2 - 3 * (p : ℚ) * (k : ℚ) + 3 * (k : ℚ) ^ 2) /
            (((k ^ 3 * (p - k) ^ 3 : ℕ) : ℚ)) := by
        push_cast; field_simp [hk0, hpk0]; rw [hsub_cast]; ring
      rw [heq]
      have hp1 : PDiv p 1 (p : ℚ) := PDiv.p p
      have hpoly : PDiv p 0 ((p : ℚ) ^ 2 - 3 * (p : ℚ) * (k : ℚ) + 3 * (k : ℚ) ^ 2) :=
        PDiv.of_int_eq ((p : ℤ) ^ 2 - 3 * (p : ℤ) * (k : ℤ) + 3 * (k : ℤ) ^ 2) (by push_cast; ring)
      exact (hp1.mul_zero hpoly).div_nat_coprime ((hck.pow_left 3).mul_left (hcpk.pow_left 3))
    have hH0 : PDiv p 0 (H (p - k)) := by
      apply PDiv.sum hp
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega))
    have hrew : H k / (k : ℚ) ^ 3 + H (p - k) / ((p - k : ℕ) : ℚ) ^ 3 + ((k : ℚ)⁻¹) ^ 4 =
        H (p - k) * ((((p - k : ℕ) : ℚ) ^ 3)⁻¹ + ((k : ℚ) ^ 3)⁻¹) -
          (H (p - k) - (H k + (k : ℚ)⁻¹)) / (((k ^ 3 : ℕ) : ℚ)) := by
      push_cast; field_simp [hk0, hpk0]; ring
    rw [hrew]
    exact (hH0.zero_mul hcube_inv).sub hp ((hH_symm k hk).div_nat_coprime (hck.pow_left 3))
  simpa using htot.sub hp h4

-- ============================================================
-- Step 3: Exact binomial identities
-- ============================================================

private lemma choose_add_sub_one_succ (n k : ℕ) (hn : 1 ≤ n) :
    (((n + (k + 1) - 1).choose (k + 1) : ℕ) : ℚ) =
      (((n + k - 1).choose k : ℕ) : ℚ) * (((n + k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ)) := by
  have hnat : (k + 1) * (n + k).choose (k + 1) = (n + k) * (n + k - 1).choose k := by
    have h := Nat.add_one_mul_choose_eq (n + k - 1) k
    have h1 : n + k - 1 + 1 = n + k := by omega
    rw [h1] at h
    linarith
  have h1 : n + (k + 1) - 1 = n + k := by omega
  rw [h1]
  have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [← mul_div_assoc, eq_div_iff hk0]
  have hq : ((k + 1 : ℕ) : ℚ) * (((n + k).choose (k + 1) : ℕ) : ℚ) =
      ((n + k : ℕ) : ℚ) * (((n + k - 1).choose k : ℕ) : ℚ) := by
    exact_mod_cast hnat
  linarith

private lemma choose_add_sub_one_eq_prod (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (((n + k - 1).choose k : ℕ) : ℚ) =
      ((n : ℚ) / (k : ℚ)) * ∏ j ∈ Finset.Ico 1 k, (1 + (n : ℚ) / (j : ℚ)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.add_sub_cancel, Nat.choose_one_right, Nat.cast_one, div_one,
      Finset.Ico_self, Finset.prod_empty, mul_one]
  | succ k hk ih =>
    rw [choose_add_sub_one_succ n k hn, ih, Finset.prod_Ico_succ_top hk]
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    push_cast
    field_simp [hk0, hk1]
    ring

private lemma choose_add_eq_prod (n u : ℕ) :
    (((n + u).choose u : ℕ) : ℚ) = ∏ i ∈ Finset.Ico 1 (u + 1), (1 + (n : ℚ) / (i : ℚ)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hnat : (u + 1) * (n + u + 1).choose (u + 1) = (n + u + 1) * (n + u).choose u := by
      have h := Nat.add_one_mul_choose_eq (n + u) u
      linarith
    have hu1 : ((u + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero u)
    have hq : (((n + (u + 1)).choose (u + 1) : ℕ) : ℚ) =
        (((n + u).choose u : ℕ) : ℚ) * (((n + u + 1 : ℕ) : ℚ) / ((u + 1 : ℕ) : ℚ)) := by
      rw [show n + (u + 1) = n + u + 1 by omega]
      rw [← mul_div_assoc, eq_div_iff hu1]
      have : ((u + 1 : ℕ) : ℚ) * (((n + u + 1).choose (u + 1) : ℕ) : ℚ) =
          ((n + u + 1 : ℕ) : ℚ) * (((n + u).choose u : ℕ) : ℚ) := by
        exact_mod_cast hnat
      linarith
    rw [hq, ih, Finset.prod_Ico_succ_top (by omega : 1 ≤ u + 1)]
    push_cast
    field_simp [hu1]
    ring

private lemma choose_add_sub_one_eq_mul_choose_add (n u : ℕ) (hu : 1 ≤ u) :
    (((n + u - 1).choose u : ℕ) : ℚ) =
      ((n : ℚ) / (u : ℚ)) * (((n + u - 1).choose (u - 1) : ℕ) : ℚ) := by
  have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show ((n : ℚ) / (u : ℚ)) * (((n + u - 1).choose (u - 1) : ℕ) : ℚ) =
      ((n : ℚ) * (((n + u - 1).choose (u - 1) : ℕ) : ℚ)) / (u : ℚ) by ring]
  rw [eq_div_iff hu0]
  have hnat : (n + u - 1).choose u * u = n * (n + u - 1).choose (u - 1) := by
    have h := Nat.choose_succ_right_eq (n + u - 1) (u - 1)
    have h1 : u - 1 + 1 = u := by omega
    have h2 : n + u - 1 - (u - 1) = n := by omega
    rw [h1, h2] at h
    linarith
  exact_mod_cast hnat

-- ============================================================
-- Step 4: Part 1 (p >= 7 -> p^5 | a p - 1)
-- ============================================================

private lemma part1 (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ℤ) ^ 5 ∣ OMA.S_oeis_a375178.a p - 1 := by
  apply PDiv.int_dvd_of_pdiv hp
  have hsum : ((OMA.S_oeis_a375178.a p - 1 : ℤ) : ℚ) =
      ∑ k ∈ Finset.Ico 1 p, (((p + k - 1).choose k : ℕ) : ℚ) ^ 3 := by
    simp only [OMA.S_oeis_a375178.a]
    push_cast
    have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; have := hp.pos; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp
  rw [hsum]
  let H : ℕ → ℚ := fun k => ∑ j ∈ Finset.Ico 1 k, (j : ℚ)⁻¹
  have hmain : PDiv p 5 (∑ k ∈ Finset.Ico 1 p,
      ((p : ℚ) ^ 3 * ((k : ℚ)⁻¹) ^ 3 + 3 * (p : ℚ) ^ 4 * (H k / (k : ℚ) ^ 3))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : PDiv p 5 ((p : ℚ) ^ 3 * ∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) ^ 3) :=
      (PDiv.pow_p p 3).mul (wolstenholme_H3 hp hp7)
    have h2 : PDiv p 5 (3 * (p : ℚ) ^ 4 * ∑ k ∈ Finset.Ico 1 p, H k / (k : ℚ) ^ 3) := by
      have h34 : PDiv p 4 (3 * (p : ℚ) ^ 4) := (PDiv.intCast p 3).zero_mul (PDiv.pow_p p 4)
      exact h34.mul (sum_H_div_cube hp hp7)
    exact h1.add hp h2
  have hdiff : PDiv p 5 ((∑ k ∈ Finset.Ico 1 p, (((p + k - 1).choose k : ℕ) : ℚ) ^ 3) -
      ∑ k ∈ Finset.Ico 1 p,
        ((p : ℚ) ^ 3 * ((k : ℚ)⁻¹) ^ 3 + 3 * (p : ℚ) ^ 4 * (H k / (k : ℚ) ^ 3))) := by
    rw [← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro k hk
    have hkm := Finset.mem_Ico.mp hk
    rw [choose_add_sub_one_eq_prod p k hp.one_le hkm.1, mul_pow]
    set P : ℚ := ∏ j ∈ Finset.Ico 1 k, (1 + (p : ℚ) / (j : ℚ))
    have hf : ∀ j ∈ Finset.Ico 1 k, PDiv p 1 ((p : ℚ) / (j : ℚ)) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hcj : Nat.Coprime j p := coprime_of_not_dvd hp (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
      exact (PDiv.p p).div_nat_coprime hcj
    have hPlin : PDiv p 2 (P - 1 - (p : ℚ) * H k) := by
      have h := prod_one_add_sub_linear hp (Finset.Ico 1 k) (fun j => (p : ℚ) / (j : ℚ)) hf
      have hsumH : (∑ j ∈ Finset.Ico 1 k, (p : ℚ) / (j : ℚ)) = (p : ℚ) * H k := by
        simp only [H, Finset.mul_sum, div_eq_mul_inv]
      rwa [hsumH] at h
    have hPsub : PDiv p 1 (P - 1) := prod_one_add_sub_one hp _ _ hf
    have hP3 : PDiv p 2 (P ^ 3 - 1 - 3 * (p : ℚ) * H k) := by
      have hrew : P ^ 3 - 1 - 3 * (p : ℚ) * H k =
          3 * (P - 1 - (p : ℚ) * H k) + (P - 1) ^ 2 * (P + 2) := by ring
      rw [hrew]
      have hA : PDiv p 2 (3 * (P - 1 - (p : ℚ) * H k)) := (PDiv.intCast p 3).zero_mul hPlin
      have hP0 : PDiv p 0 (P + 2) := by
        have hP' : PDiv p 0 P := by
          have := (hPsub.mono (Nat.zero_le 1)).add hp (PDiv.intCast p 1)
          simpa using this
        exact hP'.add hp (PDiv.intCast p 2)
      have hP2 : PDiv p 2 ((P - 1) ^ 2) := by simpa using hPsub.pow 2
      have hB : PDiv p 2 ((P - 1) ^ 2 * (P + 2)) := hP2.mul_zero hP0
      exact hA.add hp hB
    have hrew2 : ((p : ℚ) / (k : ℚ)) ^ 3 * P ^ 3 -
        ((p : ℚ) ^ 3 * ((k : ℚ)⁻¹) ^ 3 + 3 * (p : ℚ) ^ 4 * (H k / (k : ℚ) ^ 3)) =
        ((p : ℚ) ^ 3 * (P ^ 3 - 1 - 3 * (p : ℚ) * H k)) / (((k ^ 3 : ℕ) : ℚ)) := by
      push_cast; ring
    rw [hrew2]
    have hck : Nat.Coprime k p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    exact ((PDiv.pow_p p 3).mul hP3).div_nat_coprime (hck.pow_left 3)
  simpa using hdiff.add hp hmain

-- ============================================================
-- Step 5: Exact factorizations for N = p^r, M = p^(r-1)
-- ============================================================

private def PProd (p r u : ℕ) : ℚ :=
  ∏ t ∈ USet p u 1, (1 + ((p ^ r : ℕ) : ℚ) / (t : ℚ))

private lemma PProd_zero (p r : ℕ) : PProd p r 0 = 1 := by
  simp [PProd, USet]

private lemma PProd_succ (p r u : ℕ) (hp : p.Prime) :
    PProd p r (u + 1) = PProd p r u *
      ∏ j ∈ Finset.Ico 1 p, (1 + ((p ^ r : ℕ) : ℚ) / ((p * u + j : ℕ) : ℚ)) := by
  simp only [PProd]
  rw [prod_USet_split_p p (u + 1) hp, prod_USet_split_p p u hp, Finset.prod_range_succ]

private lemma choose_div_eq_PProd (p r u : ℕ) (hp : p.Prime) (hr : 1 ≤ r) :
    (((p ^ r + p * u - 1).choose (p * u) : ℕ) : ℚ) =
      (((p ^ (r - 1) + u - 1).choose u : ℕ) : ℚ) * PProd p r u := by
  have hN : p ^ r = p * p ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
  have hM1 : 1 ≤ p ^ (r - 1) := Nat.one_le_pow _ _ hp.pos
  have hN1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
  induction u with
  | zero => simp [PProd_zero]
  | succ u ih =>
    rw [PProd_succ p r u hp, choose_add_sub_one_succ (p ^ (r - 1)) u hM1]
    have hstep : (((p ^ r + p * (u + 1) - 1).choose (p * (u + 1)) : ℕ) : ℚ) =
        (((p ^ r + p * u - 1).choose (p * u) : ℕ) : ℚ) *
          ∏ s ∈ Finset.range p, (((p ^ r + p * u + s : ℕ) : ℚ) / ((p * u + s + 1 : ℕ) : ℚ)) := by
      have hgen : ∀ m : ℕ,
          (((p ^ r + (p * u + m) - 1).choose (p * u + m) : ℕ) : ℚ) =
            (((p ^ r + p * u - 1).choose (p * u) : ℕ) : ℚ) *
              ∏ s ∈ Finset.range m, (((p ^ r + p * u + s : ℕ) : ℚ) / ((p * u + s + 1 : ℕ) : ℚ)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [show p * u + (m + 1) = (p * u + m) + 1 by omega]
          rw [choose_add_sub_one_succ (p ^ r) (p * u + m) hN1, ihm, Finset.prod_range_succ]
          rw [show p ^ r + (p * u + m) = p ^ r + p * u + m by omega]
          ring
      simpa [mul_add] using hgen p
    rw [hstep, ih]
    have hnum_split : (∏ s ∈ Finset.range p, (((p ^ r + p * u + s : ℕ) : ℚ) / ((p * u + s + 1 : ℕ) : ℚ))) =
        (((p ^ (r - 1) + u : ℕ) : ℚ) / ((u + 1 : ℕ) : ℚ)) *
          ∏ j ∈ Finset.Ico 1 p, (1 + ((p ^ r : ℕ) : ℚ) / ((p * u + j : ℕ) : ℚ)) := by
      rw [Finset.prod_div_distrib]
      have htop : (∏ s ∈ Finset.range p, ((p ^ r + p * u + s : ℕ) : ℚ)) =
          ((p * (p ^ (r - 1) + u) : ℕ) : ℚ) *
            ∏ j ∈ Finset.Ico 1 p, ((p ^ r + p * u + j : ℕ) : ℚ) := by
        have hr0 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
          ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          have := hp.pos; omega
        rw [hr0, Finset.prod_insert (by simp)]
        congr 1
        norm_cast; rw [hN]; ring
      have hbot : (∏ s ∈ Finset.range p, ((p * u + s + 1 : ℕ) : ℚ)) =
          ((p * (u + 1) : ℕ) : ℚ) * ∏ j ∈ Finset.Ico 1 p, ((p * u + j : ℕ) : ℚ) := by
        have hbij : (∏ s ∈ Finset.range p, ((p * u + s + 1 : ℕ) : ℚ)) =
            ∏ j ∈ Finset.Ico 1 (p + 1), ((p * u + j : ℕ) : ℚ) := by
          refine Finset.prod_bij (fun s _ => s + 1)
            (fun s hs => Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hs; omega))
            (fun a _ b _ h => by omega)
            (fun j hj => ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega), by
              rw [Finset.mem_Ico] at hj; omega⟩)
            (fun s _ => by congr 1)
        rw [hbij, Finset.prod_Ico_succ_top hp.one_le, mul_comm]
        congr 1
      rw [htop, hbot]
      have hprod_div : (∏ j ∈ Finset.Ico 1 p, ((p ^ r + p * u + j : ℕ) : ℚ)) /
          (∏ j ∈ Finset.Ico 1 p, ((p * u + j : ℕ) : ℚ)) =
          ∏ j ∈ Finset.Ico 1 p, (1 + ((p ^ r : ℕ) : ℚ) / ((p * u + j : ℕ) : ℚ)) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hj0 : ((p * u + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1 : ((p ^ r + p * u + j : ℕ) : ℚ) = ((p ^ r : ℕ) : ℚ) + ((p * u + j : ℕ) : ℚ) := by
          push_cast; ring
        rw [h1]
        field_simp [hj0]
        ring
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hu1 : ((u + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero u)
      have hrat : ((p * (p ^ (r - 1) + u) : ℕ) : ℚ) / ((p * (u + 1) : ℕ) : ℚ) =
          ((p ^ (r - 1) + u : ℕ) : ℚ) / ((u + 1 : ℕ) : ℚ) := by
        push_cast; field_simp [hp0, hu1]
      rw [mul_div_mul_comm, hrat, hprod_div]
    rw [hnum_split]
    ring

private lemma choose_ndiv_eq_PProd (p r u j : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (hj : 1 ≤ j) :
    (((p ^ r + p * u + j - 1).choose (p * u + j) : ℕ) : ℚ) =
      ((p ^ r : ℕ) : ℚ) * (((p ^ (r - 1) + u).choose u : ℕ) : ℚ) * PProd p r u *
        (((p * u + j : ℕ) : ℚ)⁻¹ *
          ∏ s ∈ Finset.Ico 1 j, (1 + ((p ^ r : ℕ) : ℚ) / ((p * u + s : ℕ) : ℚ))) := by
  have hN : p ^ r = p * p ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
  have hN1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
  induction j, hj using Nat.le_induction with
  | base =>
    rw [show p ^ r + p * u + 1 - 1 = p ^ r + (p * u + 1) - 1 by omega]
    rw [choose_add_sub_one_succ (p ^ r) (p * u) hN1, choose_div_eq_PProd p r u hp hr]
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    have hM_rel : (((p ^ (r - 1) + u - 1).choose u : ℕ) : ℚ) * ((p ^ r + p * u : ℕ) : ℚ) =
        ((p ^ r : ℕ) : ℚ) * (((p ^ (r - 1) + u).choose u : ℕ) : ℚ) := by
      have hnat : (p ^ (r - 1) + u - 1).choose u * (p ^ (r - 1) + u) =
          p ^ (r - 1) * (p ^ (r - 1) + u).choose u := by
        have hM1 : 1 ≤ p ^ (r - 1) := Nat.one_le_pow _ _ hp.pos
        have h1 : (p ^ (r - 1) + u).choose u = (p ^ (r - 1) + u).choose (p ^ (r - 1)) := by
          rw [← Nat.choose_symm_add]
        have h2 : (p ^ (r - 1) + u - 1).choose u =
            (p ^ (r - 1) + u - 1).choose (p ^ (r - 1) - 1) := by
          have := Nat.choose_symm (by omega : u ≤ p ^ (r - 1) + u - 1)
          rw [show p ^ (r - 1) + u - 1 - u = p ^ (r - 1) - 1 by omega] at this
          exact this.symm
        rw [h1, h2]
        have h3 := Nat.add_one_mul_choose_eq (p ^ (r - 1) + u - 1) (p ^ (r - 1) - 1)
        rw [show p ^ (r - 1) + u - 1 + 1 = p ^ (r - 1) + u by omega,
            show p ^ (r - 1) - 1 + 1 = p ^ (r - 1) by omega] at h3
        linarith
      have hq : (((p ^ (r - 1) + u - 1).choose u : ℕ) : ℚ) * ((p ^ (r - 1) + u : ℕ) : ℚ) =
          ((p ^ (r - 1) : ℕ) : ℚ) * (((p ^ (r - 1) + u).choose u : ℕ) : ℚ) := by
        exact_mod_cast hnat
      have hNcast : ((p ^ r : ℕ) : ℚ) = (p : ℚ) * ((p ^ (r - 1) : ℕ) : ℚ) := by
        exact_mod_cast hN
      have hadd : ((p ^ r + p * u : ℕ) : ℚ) = (p : ℚ) * ((p ^ (r - 1) + u : ℕ) : ℚ) := by
        have hnat_add : p ^ r + p * u = p * (p ^ (r - 1) + u) := by rw [hN]; ring
        exact_mod_cast hnat_add
      rw [hadd, hNcast]
      linear_combination (p : ℚ) * hq
    rw [div_eq_mul_inv]
    linear_combination PProd p r u * ((p * u + 1 : ℕ) : ℚ)⁻¹ * hM_rel
  | succ j hj ih =>
    rw [show p ^ r + p * u + (j + 1) - 1 = p ^ r + (p * u + j + 1) - 1 by omega,
        show p * u + (j + 1) = (p * u + j) + 1 by omega]
    rw [choose_add_sub_one_succ (p ^ r) (p * u + j) hN1]
    rw [show p ^ r + (p * u + j) - 1 = p ^ r + p * u + j - 1 by omega, ih]
    rw [Finset.prod_Ico_succ_top hj]
    have hj0 : ((p * u + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj1 : ((p * u + j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hj0, hj1]
    ring

-- ============================================================
-- Step 6: Expansions of E_1(u), E_2(u), and PProd p r u
-- ============================================================

private def E1 (p u : ℕ) : ℚ := ∑ t ∈ USet p u 1, (t : ℚ)⁻¹

private def S2 (p e : ℕ) : ℚ := ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2

private lemma sum_USet_inv_sq_blocks {p m e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    PDiv p (2 * e) ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e) := by
  rw [sum_USet_split_blocks p m e he]
  have hm : (m : ℚ) * S2 p e = ∑ q ∈ Finset.range m, S2 p e := by simp
  rw [hm, ← Finset.sum_sub_distrib]
  apply PDiv.sum hp
  intro q _
  simp only [S2]
  have hodd : PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) :=
    sum_USet_inv_pow_odd hp hp5 he ⟨1, by norm_num⟩
  have hlin : PDiv p (2 * e) (2 * (q : ℚ) * (p : ℚ) ^ e * ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) := by
    have h2q : PDiv p 0 (2 * (q : ℚ)) := PDiv.of_int_eq (2 * (q : ℤ)) (by push_cast; ring)
    have h1 : PDiv p e (2 * (q : ℚ) * (p : ℚ) ^ e) := h2q.zero_mul (PDiv.pow_p p e)
    simpa [two_mul] using h1.mul hodd
  have hrem : PDiv p (2 * e)
      (((∑ s ∈ USet p 1 e, (((q * p ^ e + s : ℕ) : ℚ)⁻¹) ^ 2) -
        ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2) +
        2 * (q : ℚ) * (p : ℚ) ^ e * ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro s hs
    have hsm := mem_USet.mp hs
    have hcs : Nat.Coprime s p := coprime_of_not_dvd hp hsm.2
    have hnd_qs : ¬ p ∣ (q * p ^ e + s) := by
      intro hd
      have hpe : p ∣ q * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q
      exact hsm.2 ((Nat.dvd_add_right hpe).mp hd)
    have hcqs : Nat.Coprime (q * p ^ e + s) p := coprime_of_not_dvd hp hnd_qs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hqs0 : ((q * p ^ e + s : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hrew : (((q * p ^ e + s : ℕ) : ℚ)⁻¹) ^ 2 - ((s : ℚ)⁻¹) ^ 2 +
        2 * (q : ℚ) * (p : ℚ) ^ e * ((s : ℚ)⁻¹) ^ 3 =
        (p : ℚ) ^ (2 * e) * ((q : ℚ) ^ 2 * (3 * (s : ℚ) + 2 * (q : ℚ) * (p : ℚ) ^ e)) /
          (((s ^ 3 * (q * p ^ e + s) ^ 2 : ℕ) : ℚ)) := by
      push_cast
      field_simp [hs0, hqs0]
      rw [show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    have hpoly : PDiv p 0 ((q : ℚ) ^ 2 * (3 * (s : ℚ) + 2 * (q : ℚ) * (p : ℚ) ^ e)) :=
      PDiv.of_int_eq ((q : ℤ) ^ 2 * (3 * (s : ℤ) + 2 * (q : ℤ) * (p : ℤ) ^ e)) (by push_cast; ring)
    exact ((PDiv.pow_p p (2 * e)).mul_zero hpoly).div_nat_coprime
      ((hcs.pow_left 3).mul_left (hcqs.pow_left 2))
  simpa using hrem.sub hp hlin

private lemma E1_cong_general {p m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p (3 * (v + 1)) (2 * E1 p (m * p ^ v) +
      ((m : ℚ) ^ 2) * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) := by
  let e := v + 1
  have he : 1 ≤ e := by omega
  have hUSet : USet p (m * p ^ v) 1 = USet p m e := by
    simp only [USet, e, pow_succ, pow_zero, one_mul, mul_assoc]
  have hE1 : E1 p (m * p ^ v) = ∑ t ∈ USet p m e, (t : ℚ)⁻¹ := by
    simp only [E1, hUSet]
  rw [hE1]
  have hpair : (∑ t ∈ USet p m e, (t : ℚ)⁻¹) =
      ∑ t ∈ USet p m e, ((m * p ^ e - t : ℕ) : ℚ)⁻¹ := by
    refine Finset.sum_bij (fun t _ => m * p ^ e - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨by have := pos_of_mem_USet (mem_USet.mpr ht); omega, fun hsub => ht.2 ?_⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro a ha b hb hab; rw [mem_USet] at ha hb; omega
    · intro t ht
      rw [mem_USet] at ht
      have ht1 := pos_of_mem_USet (mem_USet.mpr ht)
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨m * p ^ e - t, mem_USet.mpr ⟨by omega, fun hsub => ht.2 ?_⟩, by omega⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro t ht; rw [mem_USet] at ht; rw [Nat.sub_sub_self (by omega)]
  have h2E : (2 : ℚ) * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) =
      ((m : ℚ) * (p : ℚ) ^ e) *
        ∑ t ∈ USet p m e, ((t : ℚ) * ((m * p ^ e - t : ℕ) : ℚ))⁻¹ := by
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm := mem_USet.mp ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((m * p ^ e - t : ℕ) : ℚ) + (t : ℚ) = (m : ℚ) * (p : ℚ) ^ e := by
      have := Nat.sub_add_cancel (by omega : t ≤ m * p ^ e)
      exact_mod_cast this
    field_simp [ht0, hsub0]
    linarith
  have hterm_id : PDiv p (3 * e)
      (2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) +
        (m : ℚ) * (p : ℚ) ^ e * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3)) := by
    rw [h2E, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro t ht
    have htm := mem_USet.mp ht
    have hct : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
    have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
    have hnd_sub : ¬ p ∣ (m * p ^ e - t) := by
      intro hsub
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact htm.2 ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd))
    have hcsub : Nat.Coprime (m * p ^ e - t) p := coprime_of_not_dvd hp hnd_sub
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((m * p ^ e - t : ℕ) : ℚ) = (m : ℚ) * (p : ℚ) ^ e - (t : ℚ) := by
      have := Nat.cast_sub (R := ℚ) (by omega : t ≤ m * p ^ e)
      simpa [Nat.cast_mul, Nat.cast_pow] using this
    have hrew : (m : ℚ) * (p : ℚ) ^ e * ((t : ℚ) * ((m * p ^ e - t : ℕ) : ℚ))⁻¹ +
        (m : ℚ) * (p : ℚ) ^ e * ((t : ℚ)⁻¹) ^ 2 +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * ((t : ℚ)⁻¹) ^ 3 =
        (p : ℚ) ^ (3 * e) * (m : ℚ) ^ 3 / (((t ^ 3 * (m * p ^ e - t) : ℕ) : ℚ)) := by
      push_cast
      field_simp [ht0, hsub0]
      rw [hsub_cast,
          show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm],
          show (p : ℚ) ^ (3 * e) = ((p : ℚ) ^ e) ^ 3 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    exact ((PDiv.pow_p p (3 * e)).mul_zero (PDiv.of_int_eq ((m : ℤ) ^ 3) (by push_cast; ring))).div_nat_coprime
      ((hct.pow_left 3).mul_left hcsub)
  have hmid : PDiv p (3 * e) ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) *
      ∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) := by
    have h1 : PDiv p (2 * e) ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e)) :=
      (PDiv.of_int_eq ((m : ℤ) ^ 2) (by push_cast; ring)).zero_mul (PDiv.pow_p p (2 * e))
    have h2 : PDiv p e (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) :=
      sum_USet_inv_pow_odd hp hp5 he ⟨1, by norm_num⟩
    have hm := h1.mul h2
    rwa [show 2 * e + e = 3 * e by omega] at hm
  have hsq : PDiv p (3 * e) ((m : ℚ) * (p : ℚ) ^ e *
      ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e)) := by
    have h1 : PDiv p e ((m : ℚ) * (p : ℚ) ^ e) :=
      (PDiv.natCast p m).zero_mul (PDiv.pow_p p e)
    have hm := h1.mul (sum_USet_inv_sq_blocks (m := m) hp hp5 he)
    rwa [show e + 2 * e = 3 * e by omega] at hm
  have hcomb : 2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) + (m : ℚ) ^ 2 * (p : ℚ) ^ e * S2 p e =
      (2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) +
        (m : ℚ) * (p : ℚ) ^ e * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3)) -
      (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) -
      (m : ℚ) * (p : ℚ) ^ e * ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e) := by ring
  rw [hcomb]
  exact (hterm_id.sub hp hmid).sub hp hsq

private lemma E1_pdiv_bound {p m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p (2 * v + 2) (E1 p (m * p ^ v)) := by
  have h1 := E1_cong_general (p := p) (m := m) (v := v) hp hp5
  have hS2 : PDiv p (v + 1) (S2 p (v + 1)) := sum_USet_inv_sq hp hp5 (by omega)
  have h2 : PDiv p (2 * v + 2) ((m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) := by
    have ha : PDiv p (v + 1) ((m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1)) :=
      (PDiv.of_int_eq ((m : ℤ) ^ 2) (by push_cast; ring)).zero_mul (PDiv.pow_p p (v + 1))
    have hm := ha.mul hS2
    rwa [show v + 1 + (v + 1) = 2 * v + 2 by omega] at hm
  have h2E : PDiv p (2 * v + 2) (2 * E1 p (m * p ^ v)) := by
    have := (h1.mono (by omega : 2 * v + 2 ≤ 3 * (v + 1))).sub hp h2
    simpa using this
  exact PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
    (by simpa using h2E)

private lemma sum_two_mul_add_one (m : ℕ) :
    (∑ i ∈ Finset.range m, (2 * (i : ℚ) + 1)) = (m : ℚ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_two_mul_add_one_mul_succ (m : ℕ) :
    (∑ i ∈ Finset.range m, (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1)) =
      (m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma E1_cong_v0 {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    let A1 : ℚ := ∑ j ∈ Finset.Ico 1 p, (((j * (p - j) : ℕ) : ℚ))⁻¹
    let A2 : ℚ := ∑ j ∈ Finset.Ico 1 p, ((((j * (p - j) : ℕ) : ℚ)) ^ 2)⁻¹
    PDiv p 5 (2 * E1 p m - (p : ℚ) * A1 * (m : ℚ) ^ 2 +
      (p : ℚ) ^ 3 * A2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2)) := by
  intro A1 A2
  have hsplit : E1 p m = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico 1 p, ((p * i + j : ℕ) : ℚ)⁻¹ := by
    simp only [E1]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun t _ => (t / p, t % p)) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet, pow_one] at ht
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht.1), ?_, Nat.mod_lt t hp.pos⟩
      by_contra h0
      exact ht.2 (Nat.dvd_of_mod_eq_zero (by omega))
    · intro a _ b _ hab
      have h1 : a / p = b / p := congrArg Prod.fst hab
      have h2 : a % p = b % p := congrArg Prod.snd hab
      rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
    · intro ⟨i, j⟩ hij
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hij
      refine ⟨p * i + j, mem_USet.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [pow_one]
        calc p * i + j < p * i + p := by omega
          _ = (i + 1) * p := by ring
          _ ≤ m * p := Nat.mul_le_mul_right _ (by omega)
      · intro hd
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p i)).mp hd)
        omega
      · ext <;> dsimp
        · rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hij.2.2, add_zero]
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hij.2.2]
    · intro t _; dsimp; rw [Nat.div_add_mod]
  have h2E : 2 * E1 p m = ∑ i ∈ Finset.range m,
      ((p : ℚ) * (2 * (i : ℚ) + 1)) *
        ∑ j ∈ Finset.Ico 1 p,
          (((p * i + j : ℕ) : ℚ) * ((p * i + (p - j) : ℕ) : ℚ))⁻¹ := by
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpair : (∑ j ∈ Finset.Ico 1 p, ((p * i + j : ℕ) : ℚ)⁻¹) =
        ∑ j ∈ Finset.Ico 1 p, ((p * i + (p - j) : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_bij (fun j _ => p - j)
        (fun j hj => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega))
        (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
        (fun j hj => ⟨p - j, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by
          rw [Finset.mem_Ico] at hj; omega⟩)
        (fun j hj => by rw [Finset.mem_Ico] at hj; rw [Nat.sub_sub_self (by omega)])
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have h1 : ((p * i + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((p * i + (p - j) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : j ≤ p)
    field_simp [h1, h2]
    push_cast
    rw [hsub]; ring
  have hA1 : (p : ℚ) * A1 * (m : ℚ) ^ 2 =
      ∑ i ∈ Finset.range m, ((p : ℚ) * (2 * (i : ℚ) + 1)) * A1 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_two_mul_add_one]; ring
  have hA2 : (p : ℚ) ^ 3 * A2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2) =
      ∑ i ∈ Finset.range m,
        ((p : ℚ) ^ 3 * (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1)) * A2 := by
    rw [← Finset.sum_mul]
    have : (∑ i ∈ Finset.range m, (p : ℚ) ^ 3 * (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1)) =
        (p : ℚ) ^ 3 * ∑ i ∈ Finset.range m, (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, sum_two_mul_add_one_mul_succ]; ring
  rw [h2E, hA1, hA2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply PDiv.sum hp
  intro i _
  simp only [A1, A2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply PDiv.sum hp
  intro j hj
  rw [Finset.mem_Ico] at hj
  set d : ℕ := j * (p - j)
  set D : ℕ := (p * i + j) * (p * i + (p - j))
  have hD_eq : (D : ℚ) = (d : ℚ) + (p : ℚ) ^ 2 * (i : ℚ) * ((i : ℚ) + 1) := by
    simp only [D, d]
    have hsub : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : j ≤ p)
    push_cast; rw [hsub]; ring
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hrew : (p : ℚ) * (2 * (i : ℚ) + 1) *
        (((p * i + j : ℕ) : ℚ) * ((p * i + (p - j) : ℕ) : ℚ))⁻¹ -
      (p : ℚ) * (2 * (i : ℚ) + 1) * (((j * (p - j) : ℕ) : ℚ))⁻¹ +
      (p : ℚ) ^ 3 * (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1) *
        ((((j * (p - j) : ℕ) : ℚ)) ^ 2)⁻¹ =
      (p : ℚ) ^ 5 * ((2 * (i : ℚ) + 1) * ((i : ℚ) * ((i : ℚ) + 1)) ^ 2) /
        (((d ^ 2 * D : ℕ) : ℚ)) := by
    have hD_cast : (((p * i + j : ℕ) : ℚ) * ((p * i + (p - j) : ℕ) : ℚ)) = (D : ℚ) := by
      simp only [D, Nat.cast_mul]
    rw [hD_cast]
    change (p : ℚ) * (2 * (i : ℚ) + 1) * (D : ℚ)⁻¹ -
      (p : ℚ) * (2 * (i : ℚ) + 1) * (d : ℚ)⁻¹ +
      (p : ℚ) ^ 3 * (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1) * ((d : ℚ) ^ 2)⁻¹ =
      (p : ℚ) ^ 5 * ((2 * (i : ℚ) + 1) * ((i : ℚ) * ((i : ℚ) + 1)) ^ 2) /
        (((d ^ 2 * D : ℕ) : ℚ))
    push_cast
    field_simp [hd0, hD0]
    rw [hD_eq]; ring
  rw [hrew]
  have hcj : Nat.Coprime j p := coprime_of_not_dvd hp (fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega)
  have hcpj : Nat.Coprime (p - j) p := coprime_of_not_dvd hp (fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega)
  have hcd : Nat.Coprime d p := hcj.mul_left hcpj
  have hcD : Nat.Coprime D p := by
    have hc1 : Nat.Coprime (p * i + j) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p i)).mp hd); omega)
    have hc2 : Nat.Coprime (p * i + (p - j)) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p i)).mp hd); omega)
    exact hc1.mul_left hc2
  have hpoly : PDiv p 0 ((2 * (i : ℚ) + 1) * ((i : ℚ) * ((i : ℚ) + 1)) ^ 2) :=
    PDiv.of_int_eq ((2 * (i : ℤ) + 1) * ((i : ℤ) * ((i : ℤ) + 1)) ^ 2) (by push_cast; ring)
  exact ((PDiv.pow_p p 5).mul_zero hpoly).div_nat_coprime ((hcd.pow_left 2).mul_left hcD)

private lemma A1_pdiv_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 1 (∑ j ∈ Finset.Ico 1 p, (((j * (p - j) : ℕ) : ℚ))⁻¹) := by
  have hrel : (p : ℚ) * (∑ j ∈ Finset.Ico 1 p, (((j * (p - j) : ℕ) : ℚ))⁻¹) =
      2 * (∑ j ∈ Finset.Ico 1 p, (j : ℚ)⁻¹) := by
    have hpair : (∑ j ∈ Finset.Ico 1 p, (j : ℚ)⁻¹) =
        ∑ j ∈ Finset.Ico 1 p, ((p - j : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_bij (fun j _ => p - j)
        (fun j hj => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega))
        (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
        (fun j hj => ⟨p - j, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by
          rw [Finset.mem_Ico] at hj; omega⟩)
        (fun j hj => by rw [Finset.mem_Ico] at hj; rw [Nat.sub_sub_self (by omega)])
    rw [two_mul, Finset.mul_sum]
    conv_rhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpj0 : ((p - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((p - j : ℕ) : ℚ) + (j : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : j ≤ p)
    push_cast; field_simp [hj0, hpj0]; linarith
  apply PDiv.cancel_p_pow (m := 1) hp
  rw [pow_one, hrel]
  exact (PDiv.intCast p 2).zero_mul (wolstenholme_H1 hp hp5)

private lemma PProd_quad_expand {p r u : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p (3 * r) (PProd p r u - 1 - (p : ℚ) ^ r * E1 p u -
      ((p : ℚ) ^ (2 * r)) * ((E1 p u) ^ 2 - ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) / 2) := by
  have hf : ∀ t ∈ USet p u 1, PDiv p r (((p ^ r : ℕ) : ℚ) / (t : ℚ)) := by
    intro t ht
    exact (PDiv.natCast_pow_p p r).div_nat_coprime (coprime_of_not_dvd hp (mem_USet.mp ht).2)
  have hq := prod_one_add_sub_quad hp (by omega) (USet p u 1)
    (fun t => ((p ^ r : ℕ) : ℚ) / (t : ℚ)) hf
  have h1 : (∑ t ∈ USet p u 1, ((p ^ r : ℕ) : ℚ) / (t : ℚ)) = (p : ℚ) ^ r * E1 p u := by
    simp only [E1, Finset.mul_sum, div_eq_mul_inv, Nat.cast_pow]
  have h2 : (∑ t ∈ USet p u 1, (((p ^ r : ℕ) : ℚ) / (t : ℚ)) ^ 2) =
      (p : ℚ) ^ (2 * r) * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.cast_pow, div_eq_mul_inv, mul_pow, ← pow_mul, mul_comm r 2]
  have h3 : (((p : ℚ) ^ r * E1 p u) ^ 2 - (p : ℚ) ^ (2 * r) * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) / 2 =
      (p : ℚ) ^ (2 * r) * ((E1 p u) ^ 2 - ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) / 2 := by
    rw [mul_pow, ← pow_mul, mul_comm r 2]; ring
  rw [h1, h2, h3] at hq
  exact hq

private lemma PProd_sub_one_bound {p r m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hv : v + 2 ≤ r) :
    PDiv p (r + 2 + 2 * v) (PProd p r (m * p ^ v) - 1) := by
  have hq := PProd_quad_expand (p := p) (r := r) (u := m * p ^ v) hp hp5
  have hE1 : PDiv p (2 * v + 2) (E1 p (m * p ^ v)) := E1_pdiv_bound hp hp5
  have ht1 : PDiv p (r + 2 + 2 * v) ((p : ℚ) ^ r * E1 p (m * p ^ v)) := by
    have hm := (PDiv.pow_p p r).mul hE1
    rwa [show r + (2 * v + 2) = r + 2 + 2 * v by omega] at hm
  have hUSet : USet p (m * p ^ v) 1 = USet p m (v + 1) := by
    simp only [USet, pow_succ, pow_zero, one_mul, mul_assoc]
  have hsq : PDiv p (v + 1) (∑ t ∈ USet p (m * p ^ v) 1, ((t : ℚ)⁻¹) ^ 2) := by
    rw [hUSet]
    have hb := (sum_USet_inv_sq_blocks (p := p) (m := m) (e := v + 1) hp hp5 (by omega)).mono
      (by omega : v + 1 ≤ 2 * (v + 1))
    have hmS2 : PDiv p (v + 1) ((m : ℚ) * S2 p (v + 1)) :=
      (PDiv.natCast p m).zero_mul (sum_USet_inv_sq hp hp5 (by omega))
    simpa using hb.add hp hmS2
  have ht2 : PDiv p (2 * r + v + 1)
      ((p : ℚ) ^ (2 * r) * ((E1 p (m * p ^ v)) ^ 2 -
        ∑ t ∈ USet p (m * p ^ v) 1, ((t : ℚ)⁻¹) ^ 2) / 2) := by
    have hE1_sq : PDiv p (v + 1) ((E1 p (m * p ^ v)) ^ 2) :=
      (hE1.pow 2).mono (by omega)
    have hdiff := hE1_sq.sub hp hsq
    have hmul := (PDiv.pow_p p (2 * r)).mul hdiff
    have hdiv := hmul.div_nat_coprime (coprime_two_of_ge_five hp hp5)
    simpa [Nat.cast_ofNat, show 2 * r + (v + 1) = 2 * r + v + 1 by omega] using hdiv
  have hrew : PProd p r (m * p ^ v) - 1 =
      (PProd p r (m * p ^ v) - 1 - (p : ℚ) ^ r * E1 p (m * p ^ v) -
        (p : ℚ) ^ (2 * r) * ((E1 p (m * p ^ v)) ^ 2 -
          ∑ t ∈ USet p (m * p ^ v) 1, ((t : ℚ)⁻¹) ^ 2) / 2) +
      (p : ℚ) ^ r * E1 p (m * p ^ v) +
      (p : ℚ) ^ (2 * r) * ((E1 p (m * p ^ v)) ^ 2 -
        ∑ t ∈ USet p (m * p ^ v) 1, ((t : ℚ)⁻¹) ^ 2) / 2 := by ring
  rw [hrew]
  exact ((hq.mono (by omega)).add hp ht1).add hp (ht2.mono (by omega))

-- ============================================================
-- Step 7: Congruences for C(M + u, u) and S_ndiv
-- ============================================================

private lemma div_M_by_lt_pdiv {p r i : ℕ} (hp : p.Prime) (hi1 : 1 ≤ i) (hiM : i < p ^ (r - 1)) :
    PDiv p (r - 1 - padicValNat p i) (((p ^ (r - 1) : ℕ) : ℚ) / (i : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p i
  have hv_dvd : p ^ v ∣ i := pow_padicValNat_dvd
  have hv_lt : v < r - 1 := by
    by_contra hge
    have hle : r - 1 ≤ v := by omega
    have hdvd : p ^ (r - 1) ∣ i := dvd_trans (pow_dvd_pow p hle) hv_dvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  rcases hv_dvd with ⟨b, hb⟩
  have hcop : Nat.Coprime b p := by
    apply coprime_of_not_dvd hp
    intro hpb
    have hdvd1 : p ^ (v + 1) ∣ i := by
      rcases hpb with ⟨c, hc⟩
      exact ⟨c, by rw [hb, hc, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le (by omega : i ≠ 0)).mp hdvd1
    omega
  have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hrew : ((p ^ (r - 1) : ℕ) : ℚ) / (i : ℚ) = ((p : ℚ) ^ (r - 1 - v)) / (b : ℚ) := by
    have hM : ((p ^ (r - 1) : ℕ) : ℚ) = (p : ℚ) ^ (r - 1 - v) * (p : ℚ) ^ v := by
      rw [← pow_add, Nat.sub_add_cancel (by omega), Nat.cast_pow]
    have hi_q : (i : ℚ) = (p : ℚ) ^ v * (b : ℚ) := by exact_mod_cast hb
    rw [hM, hi_q]
    field_simp [hpv0]
  rw [hrew]
  exact (PDiv.pow_p p (r - 1 - v)).div_nat_coprime hcop

private lemma padicValNat_lt_of_lt_pow {p k i : ℕ} (hp : p.Prime) (hi1 : 1 ≤ i) (hik : i < p ^ k) :
    padicValNat p i < k := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hge
  have hdvd : p ^ k ∣ i := dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma choose_M_add_u_mod_p {p r u : ℕ} (hp : p.Prime) (hu : u < p ^ (r - 1)) :
    PDiv p 1 ((((p ^ (r - 1) + u).choose u : ℕ) : ℚ) - 1) := by
  rw [choose_add_eq_prod]
  apply prod_one_add_sub_one hp
  intro i hi
  rw [Finset.mem_Ico] at hi
  have hv := padicValNat_lt_of_lt_pow hp hi.1 (by omega : i < p ^ (r - 1))
  exact (div_M_by_lt_pdiv hp hi.1 (by omega)).mono (by omega)

private lemma choose_2M_sub_one_mod_p2 {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    PDiv p 2 ((((2 * p ^ (r - 1) - 1).choose (p ^ (r - 1) - 1) : ℕ) : ℚ) - 1) := by
  set M := p ^ (r - 1)
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ hp.pos
  have h2M : 2 * M - 1 = M + (M - 1) := by omega
  rw [h2M, choose_add_eq_prod, show M - 1 + 1 = M by omega]
  let S := Finset.Ico 1 M
  let S1 := S.filter (fun i => p ^ (r - 2) ∣ i)
  let S2f := S.filter (fun i => ¬ p ^ (r - 2) ∣ i)
  have hsplit : (∏ i ∈ S, (1 + (M : ℚ) / (i : ℚ))) =
      (∏ i ∈ S1, (1 + (M : ℚ) / (i : ℚ))) * (∏ i ∈ S2f, (1 + (M : ℚ) / (i : ℚ))) :=
    (Finset.prod_filter_mul_prod_filter_not S _ _).symm
  rw [hsplit]
  have hP2 : PDiv p 2 ((∏ i ∈ S2f, (1 + (M : ℚ) / (i : ℚ))) - 1) := by
    apply prod_one_add_sub_one hp
    intro i hi
    simp only [S2f, S, Finset.mem_filter, Finset.mem_Ico] at hi
    have : Fact p.Prime := ⟨hp⟩
    have hv : padicValNat p i < r - 2 := by
      by_contra hge
      exact hi.2 (dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd)
    exact (div_M_by_lt_pdiv hp hi.1.1 hi.1.2).mono (by omega)
  have hP1_eq : (∏ i ∈ S1, (1 + (M : ℚ) / (i : ℚ))) =
      ∏ m ∈ Finset.Ico 1 p, (1 + (p : ℚ) / (m : ℚ)) := by
    refine Finset.prod_bij (fun i _ => i / p ^ (r - 2)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S1, S, Finset.mem_filter, Finset.mem_Ico] at hi
      rw [Finset.mem_Ico]
      have hMpow : M = p * p ^ (r - 2) := by
        simp only [M]; conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm]
      have hqpos : 0 < p ^ (r - 2) := pow_pos hp.pos (r - 2)
      rcases hi.2 with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m hqpos]
      have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hi; exact absurd hi.1.1 (by norm_num)
      have hmp : m < p := by
        by_contra hge
        have : M ≤ p ^ (r - 2) * m := by
          rw [hMpow, mul_comm p]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      exact ⟨hm1, hmp⟩
    · intro a ha b hb hab
      simp only [S1, S, Finset.mem_filter] at ha hb
      rcases ha.2 with ⟨ma, rfl⟩; rcases hb.2 with ⟨mb, rfl⟩
      have hqpos : 0 < p ^ (r - 2) := pow_pos hp.pos (r - 2)
      rw [Nat.mul_div_cancel_left _ hqpos, Nat.mul_div_cancel_left _ hqpos] at hab
      rw [hab]
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hMpow : M = p * p ^ (r - 2) := by
        simp only [M]; conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm]
      have hqpos : 0 < p ^ (r - 2) := pow_pos hp.pos (r - 2)
      refine ⟨p ^ (r - 2) * m, ?_, Nat.mul_div_cancel_left m hqpos⟩
      simp only [S1, S, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.mul_pos hqpos (by omega), ?_⟩, dvd_mul_right _ _⟩
      rw [hMpow, mul_comm p]; exact Nat.mul_lt_mul_of_pos_left hm.2 hqpos
    · intro i hi
      simp only [S1, S, Finset.mem_filter, Finset.mem_Ico] at hi
      have hMpow : M = p * p ^ (r - 2) := by
        simp only [M]; conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm]
      have hqpos : 0 < p ^ (r - 2) := pow_pos hp.pos (r - 2)
      rcases hi.2 with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m hqpos]
      have hq0 : ((p ^ (r - 2) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
      have hMq : (M : ℚ) = (p : ℚ) * ((p ^ (r - 2) : ℕ) : ℚ) := by exact_mod_cast hMpow
      rw [hMq, Nat.cast_mul]
      congr 1; field_simp [hq0]
  have hP1 : PDiv p 2 ((∏ i ∈ S1, (1 + (M : ℚ) / (i : ℚ))) - 1) := by
    rw [hP1_eq]
    have hf : ∀ m ∈ Finset.Ico 1 p, PDiv p 1 ((p : ℚ) / (m : ℚ)) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      exact (PDiv.p p).div_nat_coprime
        (coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega))
    have hlin := prod_one_add_sub_linear hp (Finset.Ico 1 p) (fun m => (p : ℚ) / (m : ℚ)) hf
    have hsum : PDiv p 2 (∑ m ∈ Finset.Ico 1 p, (p : ℚ) / (m : ℚ)) := by
      have heq : (∑ m ∈ Finset.Ico 1 p, (p : ℚ) / (m : ℚ)) =
          (p : ℚ) * ∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [heq]
      exact ((PDiv.p p).mul (wolstenholme_H1 hp hp5)).mono (by omega)
    simpa using hlin.add hp hsum
  set X := ∏ i ∈ S1, (1 + (M : ℚ) / (i : ℚ))
  set Y := ∏ i ∈ S2f, (1 + (M : ℚ) / (i : ℚ))
  have hrew : X * Y - 1 = (X - 1) * (Y - 1) + (X - 1) + (Y - 1) := by ring
  rw [hrew]
  exact (((hP1.mul hP2).mono (by omega)).add hp hP1).add hp hP2

private lemma choose_M_add_u_symm {p r u : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r)
    (hu : u < p ^ (r - 1)) :
    PDiv p 2 ((((2 * p ^ (r - 1) - 1 - u).choose (p ^ (r - 1) - 1 - u) : ℕ) : ℚ) -
      (((p ^ (r - 1) + u).choose u : ℕ) : ℚ)) := by
  set M := p ^ (r - 1)
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ hp.pos
  have hprod_rev : (((2 * M - 1 - u).choose (M - 1 - u) : ℕ) : ℚ) =
      (((2 * M - 1).choose (M - 1) : ℕ) : ℚ) *
        ∏ i ∈ Finset.Ico 1 (u + 1), (((M - i : ℕ) : ℚ) / ((2 * M - i : ℕ) : ℚ)) := by
    induction u with
    | zero => simp
    | succ u ih =>
      have ih' := ih (by omega)
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ u + 1), ← mul_assoc, ← ih']
      have hnat : (2 * M - 1 - u) * (2 * M - 1 - (u + 1)).choose (M - 1 - (u + 1)) =
          (M - 1 - u) * (2 * M - 1 - u).choose (M - 1 - u) := by
        have h := Nat.add_one_mul_choose_eq (2 * M - 1 - (u + 1)) (M - 1 - (u + 1))
        have h1 : 2 * M - 1 - (u + 1) + 1 = 2 * M - 1 - u := by omega
        have h2 : M - 1 - (u + 1) + 1 = M - 1 - u := by omega
        rw [h1, h2] at h
        linarith
      have h2Mu0 : ((2 * M - (u + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← mul_div_assoc, eq_div_iff h2Mu0]
      have h1 : 2 * M - 1 - u = 2 * M - (u + 1) := by omega
      have h2 : M - 1 - u = M - (u + 1) := by omega
      have hq : ((2 * M - (u + 1) : ℕ) : ℚ) *
            (((2 * M - 1 - (u + 1)).choose (M - 1 - (u + 1)) : ℕ) : ℚ) =
          ((M - (u + 1) : ℕ) : ℚ) * (((2 * M - 1 - u).choose (M - 1 - u) : ℕ) : ℚ) := by
        rw [← h1, ← h2]; exact_mod_cast hnat
      linarith
  rw [hprod_rev, choose_add_eq_prod]
  let f : ℕ → ℚ := fun i => ((M - i : ℕ) : ℚ) / ((2 * M - i : ℕ) : ℚ)
  let g : ℕ → ℚ := fun i => 1 + (M : ℚ) / (i : ℚ)
  have hfg : ∀ i ∈ Finset.Ico 1 (u + 1), PDiv p 2 (f i - g i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have : Fact p.Prime := ⟨hp⟩
    set v := padicValNat p i
    have hv_lt : v < r - 1 := padicValNat_lt_of_lt_pow hp hi.1 (by omega : i < M)
    rcases (pow_padicValNat_dvd (p := p) (n := i)) with ⟨b, hb⟩
    have hcop_b : Nat.Coprime b p := by
      apply coprime_of_not_dvd hp
      intro hpb
      rcases hpb with ⟨c, hc⟩
      have hdvd1 : p ^ (v + 1) ∣ i := ⟨c, by rw [hb, hc, pow_succ]; ring⟩
      have := (padicValNat_dvd_iff_le (by omega : i ≠ 0)).mp hdvd1
      omega
    have hM_div : p ^ v ∣ M := pow_dvd_pow p (by omega)
    let c : ℕ := 2 * p ^ (r - 1 - v) - b
    have h2M_sub : 2 * M - i = p ^ v * c := by
      have hM_eq : M = p ^ v * p ^ (r - 1 - v) := by
        simp only [M]; rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hbc : b < 2 * p ^ (r - 1 - v) := by
        have h1 : p ^ v * b < 2 * (p ^ v * p ^ (r - 1 - v)) := by
          rw [← hb, ← hM_eq]; omega
        have h2 : p ^ v * b < p ^ v * (2 * p ^ (r - 1 - v)) := by linarith
        exact Nat.lt_of_mul_lt_mul_left h2
      have hmul : p ^ v * c + p ^ v * b = p ^ v * (2 * p ^ (r - 1 - v)) := by
        rw [← mul_add, show c + b = 2 * p ^ (r - 1 - v) by omega]
      have : p ^ v * c + i = 2 * M := by rw [hb, hmul, ← mul_assoc, mul_comm (p ^ v) 2, mul_assoc, ← hM_eq]
      omega
    have hcop_c : Nat.Coprime c p := by
      apply coprime_of_not_dvd hp
      intro hpc
      have h1 : p ∣ 2 * p ^ (r - 1 - v) :=
        dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 2
      have hbc : c + b = 2 * p ^ (r - 1 - v) := by
        have hM_eq : M = p ^ v * p ^ (r - 1 - v) := by
          simp only [M]; rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have : p ^ v * b < p ^ v * (2 * p ^ (r - 1 - v)) := by
          rw [← hb]; linarith [show p ^ v * (2 * p ^ (r - 1 - v)) = 2 * M by rw [hM_eq]; ring]
        have := Nat.lt_of_mul_lt_mul_left this
        omega
      have hpb : p ∣ b := (Nat.dvd_add_right hpc).mp (hbc.symm ▸ h1)
      have := hcop_b.gcd_eq_one
      have h2 := Nat.dvd_gcd hpb (dvd_refl p)
      rw [this] at h2
      exact hp.not_dvd_one h2
    have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2Mi0 : ((2 * M - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrew1 : f i - g i = (-2 * (M : ℚ) ^ 2) / ((i : ℚ) * ((2 * M - i : ℕ) : ℚ)) := by
      simp only [f, g]
      have h1 : ((M - i : ℕ) : ℚ) = (M : ℚ) - (i : ℚ) := by
        exact_mod_cast Nat.cast_sub (by omega : i ≤ M)
      have h2 : ((2 * M - i : ℕ) : ℚ) = 2 * (M : ℚ) - (i : ℚ) := by
        have := Nat.cast_sub (R := ℚ) (by omega : i ≤ 2 * M)
        simpa using this
      field_simp [hi0, h2Mi0]
      rw [h1, h2]; ring
    have hrew2 : (-2 * (M : ℚ) ^ 2) / ((i : ℚ) * ((2 * M - i : ℕ) : ℚ)) =
        (-2 * (p : ℚ) ^ (2 * (r - 1 - v))) / (((b * c : ℕ) : ℚ)) := by
      have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hMq : (M : ℚ) = (p : ℚ) ^ v * (p : ℚ) ^ (r - 1 - v) := by
        simp only [M]; rw [← pow_add, Nat.add_sub_cancel' (by omega), Nat.cast_pow]
      have hiq : (i : ℚ) = (p : ℚ) ^ v * (b : ℚ) := by exact_mod_cast hb
      have h2Mq : ((2 * M - i : ℕ) : ℚ) = (p : ℚ) ^ v * (c : ℚ) := by exact_mod_cast h2M_sub
      rw [hMq, hiq, h2Mq, Nat.cast_mul, show (p : ℚ) ^ (2 * (r - 1 - v)) = ((p : ℚ) ^ (r - 1 - v)) ^ 2 by
        rw [← pow_mul, mul_comm]]
      field_simp [hpv0]
    rw [hrew1, hrew2]
    have hnum : PDiv p 2 (-2 * (p : ℚ) ^ (2 * (r - 1 - v))) :=
      (PDiv.intCast p (-2)).zero_mul ((PDiv.pow_p p (2 * (r - 1 - v))).mono (by omega))
    exact hnum.div_nat_coprime (hcop_b.mul_left hcop_c)
  have hg0 : ∀ i ∈ Finset.Ico 1 (u + 1), PDiv p 0 (g i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact (PDiv.intCast p 1).add hp ((div_M_by_lt_pdiv hp hi.1 (by omega)).mono (Nat.zero_le _))
  have hf0 : ∀ i ∈ Finset.Ico 1 (u + 1), PDiv p 0 (f i) := by
    intro i hi
    have h1 := ((hfg i hi).mono (Nat.zero_le 2)).add hp (hg0 i hi)
    simpa using h1
  have hprod_diff : PDiv p 2 ((∏ i ∈ Finset.Ico 1 (u + 1), f i) -
      ∏ i ∈ Finset.Ico 1 (u + 1), g i) :=
    PDiv.prod_sub_prod hp _ f g hf0 hg0 hfg
  have hC2M : PDiv p 2 ((((2 * M - 1).choose (M - 1) : ℕ) : ℚ) - 1) :=
    choose_2M_sub_one_mod_p2 hp hp5 hr
  have hrew : (((2 * M - 1).choose (M - 1) : ℕ) : ℚ) * (∏ i ∈ Finset.Ico 1 (u + 1), f i) -
      ∏ i ∈ Finset.Ico 1 (u + 1), g i =
      ((((2 * M - 1).choose (M - 1) : ℕ) : ℚ) - 1) * (∏ i ∈ Finset.Ico 1 (u + 1), f i) +
      ((∏ i ∈ Finset.Ico 1 (u + 1), f i) - ∏ i ∈ Finset.Ico 1 (u + 1), g i) := by ring
  rw [hrew]
  exact (hC2M.mul_zero (PDiv.prod_zero _ f hf0)).add hp hprod_diff

private lemma S_ndiv_pdiv {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    PDiv p (3 * r + 3)
      (∑ u ∈ Finset.range (p ^ (r - 1)), ∑ j ∈ Finset.Ico 1 p,
        (((p ^ r + p * u + j - 1).choose (p * u + j) : ℕ) : ℚ) ^ 3) := by
  set M := p ^ (r - 1)
  set N := p ^ r
  have hNM : N = p * M := by
    simp only [N, M]; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
  let c : ℕ → ℚ := fun u => (((M + u).choose u : ℕ) : ℚ) ^ 3
  let H : ℕ → ℚ := fun j => ∑ s ∈ Finset.Ico 1 j, (s : ℚ)⁻¹
  -- Factor out N^3 = p^(3*r)
  have hfactor : (∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
        (((N + p * u + j - 1).choose (p * u + j) : ℕ) : ℚ) ^ 3) =
      (p : ℚ) ^ (3 * r) *
        ∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
          c u * (PProd p r u) ^ 3 *
            (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 *
              (∏ s ∈ Finset.Ico 1 j, (1 + (N : ℚ) / ((p * u + s : ℕ) : ℚ))) ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [choose_ndiv_eq_PProd p r u j hp (by omega) hj.1]
    simp only [c, N, M]
    rw [show (p : ℚ) ^ (3 * r) = ((p : ℚ) ^ r) ^ 3 by rw [← pow_mul, mul_comm]]
    push_cast; ring
  rw [hfactor]
  suffices hinner : PDiv p 3 (∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
      c u * (PProd p r u) ^ 3 *
        (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 *
          (∏ s ∈ Finset.Ico 1 j, (1 + (N : ℚ) / ((p * u + s : ℕ) : ℚ))) ^ 3) by
    exact (PDiv.pow_p p (3 * r)).mul hinner
  -- First approximate each term by c u * (p*u+j)^(-3) + 3 * N * c u * H j / j^3 mod p^3
  have happrox : PDiv p 3 ((∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
      c u * (PProd p r u) ^ 3 * (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 *
        (∏ s ∈ Finset.Ico 1 j, (1 + (N : ℚ) / ((p * u + s : ℕ) : ℚ))) ^ 3) -
      ∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
        (c u * (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 +
          3 * (N : ℚ) * c u * (H j / ((j : ℚ) ^ 3)))) := by
    rw [← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro u hu
    rw [Finset.mem_range] at hu
    rw [← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hPsub : PDiv p 3 (PProd p r u - 1) := by
      have h := PProd_sub_one_bound (p := p) (r := r) (m := u) (v := 0) hp hp5 (by omega)
      simp only [pow_zero, mul_one] at h
      exact h.mono (by omega)
    have hP3 : PDiv p 3 ((PProd p r u) ^ 3 - 1) := by
      have hrew : (PProd p r u) ^ 3 - 1 =
          (PProd p r u - 1) * ((PProd p r u - 1) ^ 2 + 3 * (PProd p r u - 1) + 3) := by ring
      rw [hrew]
      have h0 : PDiv p 0 ((PProd p r u - 1) ^ 2 + 3 * (PProd p r u - 1) + 3) := by
        have hp0 : PDiv p 0 (PProd p r u - 1) := hPsub.mono (Nat.zero_le 3)
        have hp02 : PDiv p 0 ((PProd p r u - 1) ^ 2) := by simpa using hp0.pow 2
        exact (hp02.add hp ((PDiv.intCast p 3).zero_mul hp0)).add hp (PDiv.intCast p 3)
      exact hPsub.mul_zero h0
    set Q : ℚ := ∏ s ∈ Finset.Ico 1 j, (1 + (N : ℚ) / ((p * u + s : ℕ) : ℚ))
    have hfq : ∀ s ∈ Finset.Ico 1 j, PDiv p r ((N : ℚ) / ((p * u + s : ℕ) : ℚ)) := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      have hcs : Nat.Coprime (p * u + s) p := coprime_of_not_dvd hp (fun hd => by
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p u)).mp hd); omega)
      exact (PDiv.natCast_pow_p p r).div_nat_coprime hcs
    have hQsub : PDiv p r (Q - 1) := prod_one_add_sub_one hp _ _ hfq
    have hQlin : PDiv p (2 * r) (Q - 1 - (N : ℚ) * ∑ s ∈ Finset.Ico 1 j, ((p * u + s : ℕ) : ℚ)⁻¹) := by
      have h := prod_one_add_sub_linear hp (Finset.Ico 1 j)
        (fun s => (N : ℚ) / ((p * u + s : ℕ) : ℚ)) hfq
      have hs : (∑ s ∈ Finset.Ico 1 j, (N : ℚ) / ((p * u + s : ℕ) : ℚ)) =
          (N : ℚ) * ∑ s ∈ Finset.Ico 1 j, ((p * u + s : ℕ) : ℚ)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rwa [hs] at h
    have hQ3 : PDiv p 3 (Q ^ 3 - 1 - 3 * (N : ℚ) * H j) := by
      have hrew : Q ^ 3 - 1 - 3 * (N : ℚ) * H j =
          3 * (Q - 1 - (N : ℚ) * ∑ s ∈ Finset.Ico 1 j, ((p * u + s : ℕ) : ℚ)⁻¹) +
          (Q - 1) ^ 2 * (Q + 2) +
          3 * (N : ℚ) * ((∑ s ∈ Finset.Ico 1 j, ((p * u + s : ℕ) : ℚ)⁻¹) - H j) := by ring
      rw [hrew]
      have hA : PDiv p 3 (3 * (Q - 1 - (N : ℚ) * ∑ s ∈ Finset.Ico 1 j, ((p * u + s : ℕ) : ℚ)⁻¹)) :=
        (PDiv.intCast p 3).zero_mul (hQlin.mono (by omega))
      have hB : PDiv p 3 ((Q - 1) ^ 2 * (Q + 2)) := by
        have hQ0 : PDiv p 0 (Q + 2) := by
          have := (hQsub.mono (Nat.zero_le r)).add hp (PDiv.intCast p 1)
          exact (by simpa using this : PDiv p 0 Q).add hp (PDiv.intCast p 2)
        exact ((hQsub.pow 2).mono (by omega)).mul_zero hQ0
      have hC : PDiv p 3 (3 * (N : ℚ) * ((∑ s ∈ Finset.Ico 1 j, ((p * u + s : ℕ) : ℚ)⁻¹) - H j)) := by
        have hdiffH : PDiv p 1 ((∑ s ∈ Finset.Ico 1 j, ((p * u + s : ℕ) : ℚ)⁻¹) - H j) := by
          simp only [H, ← Finset.sum_sub_distrib]
          apply PDiv.sum hp
          intro s hs
          rw [Finset.mem_Ico] at hs
          have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpus0 : ((p * u + s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have heq : ((p * u + s : ℕ) : ℚ)⁻¹ - (s : ℚ)⁻¹ =
              (-(p : ℚ) * (u : ℚ)) / (((s * (p * u + s) : ℕ) : ℚ)) := by
            push_cast; field_simp [hs0, hpus0]; ring
          rw [heq]
          have hcs : Nat.Coprime s p := coprime_of_not_dvd hp (fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega)
          have hcpus : Nat.Coprime (p * u + s) p := coprime_of_not_dvd hp (fun hd => by
            have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p u)).mp hd); omega)
          have hnum : PDiv p 1 (-(p : ℚ) * (u : ℚ)) := by
            have h1 : PDiv p 1 (p : ℚ) := by simpa using PDiv.pow_p p 1
            have h2 := h1.neg.mul_zero (PDiv.natCast p u)
            simpa using h2
          exact hnum.div_nat_coprime (hcs.mul_left hcpus)
        have h3N : PDiv p 2 (3 * (N : ℚ)) :=
          (PDiv.intCast p 3).zero_mul ((PDiv.natCast_pow_p p r).mono (by omega))
        exact h3N.mul hdiffH
      exact (hA.add hp hB).add hp hC
    have hc0 : PDiv p 0 (c u) :=
      PDiv.of_int_eq ((((M + u).choose u : ℤ)) ^ 3) (by simp only [c]; push_cast; ring)
    have hQ0 : PDiv p 0 (Q ^ 3) := by
      have hQ' : PDiv p 0 Q := by
        have := (hQsub.mono (Nat.zero_le r)).add hp (PDiv.intCast p 1)
        simpa using this
      simpa using hQ'.pow 3
    have hcpuj : Nat.Coprime (p * u + j) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p u)).mp hd); omega)
    have hcj : Nat.Coprime j p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hinv_puj0 : PDiv p 0 ((((p * u + j : ℕ) : ℚ)⁻¹) ^ 3) := by
      simpa using (PDiv.inv_nat_coprime hcpuj).pow 3
    have hinv_diff : PDiv p 1 ((((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 - ((j : ℚ)⁻¹) ^ 3) := by
      have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpuj0 : ((p * u + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 - ((j : ℚ)⁻¹) ^ 3 =
          -(p : ℚ) * ((u : ℚ) * (3 * (j : ℚ) ^ 2 + 3 * (p : ℚ) * (u : ℚ) * (j : ℚ) +
            ((p : ℚ) * (u : ℚ)) ^ 2)) / (((j ^ 3 * (p * u + j) ^ 3 : ℕ) : ℚ)) := by
        push_cast; field_simp [hj0, hpuj0]; ring
      rw [heq]
      have hnum : PDiv p 1 (-(p : ℚ) * ((u : ℚ) * (3 * (j : ℚ) ^ 2 + 3 * (p : ℚ) * (u : ℚ) * (j : ℚ) +
          ((p : ℚ) * (u : ℚ)) ^ 2))) := by
        have h1 : PDiv p 1 (-(p : ℚ)) := (PDiv.p p).neg
        have h2 : PDiv p 0 ((u : ℚ) * (3 * (j : ℚ) ^ 2 + 3 * (p : ℚ) * (u : ℚ) * (j : ℚ) +
            ((p : ℚ) * (u : ℚ)) ^ 2)) :=
          PDiv.of_int_eq ((u : ℤ) * (3 * (j : ℤ) ^ 2 + 3 * (p : ℤ) * (u : ℤ) * (j : ℤ) +
            ((p : ℤ) * (u : ℤ)) ^ 2)) (by push_cast; ring)
        exact h1.mul_zero h2
      exact hnum.div_nat_coprime ((hcj.pow_left 3).mul_left (hcpuj.pow_left 3))
    have hH0 : PDiv p 0 (H j) := by
      apply PDiv.sum hp
      intro s hs; rw [Finset.mem_Ico] at hs
      exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega))
    have hrew : c u * (PProd p r u) ^ 3 * (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 * Q ^ 3 -
        (c u * (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 + 3 * (N : ℚ) * c u * (H j / (j : ℚ) ^ 3)) =
        c u * ((PProd p r u) ^ 3 - 1) * (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 * Q ^ 3 +
        c u * (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 * (Q ^ 3 - 1 - 3 * (N : ℚ) * H j) +
        3 * (N : ℚ) * c u * H j * ((((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 - ((j : ℚ)⁻¹) ^ 3) := by
      rw [div_eq_mul_inv, inv_pow]; ring
    rw [hrew]
    have hT1 : PDiv p 3 (c u * ((PProd p r u) ^ 3 - 1) * (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 * Q ^ 3) :=
      (((hc0.zero_mul hP3).mul_zero hinv_puj0).mul_zero hQ0)
    have hT2 : PDiv p 3 (c u * (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 * (Q ^ 3 - 1 - 3 * (N : ℚ) * H j)) :=
      (hc0.mul_zero hinv_puj0).zero_mul hQ3
    have hT3 : PDiv p 3 (3 * (N : ℚ) * c u * H j *
        ((((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 - ((j : ℚ)⁻¹) ^ 3)) := by
      have h3N : PDiv p 2 (3 * (N : ℚ)) :=
        (PDiv.intCast p 3).zero_mul ((PDiv.natCast_pow_p p r).mono (by omega))
      exact ((h3N.mul_zero hc0).mul_zero hH0).mul hinv_diff
    exact (hT1.add hp hT2).add hp hT3
  -- Now prove the approximated sum has PDiv p 3
  have hsum_c : PDiv p 1 (∑ u ∈ Finset.range M, c u) := by
    have h1 : PDiv p 1 ((∑ u ∈ Finset.range M, c u) - (M : ℚ)) := by
      have hM_sum : (M : ℚ) = ∑ _u ∈ Finset.range M, (1 : ℚ) := by simp
      rw [hM_sum, ← Finset.sum_sub_distrib]
      apply PDiv.sum hp
      intro u hu
      rw [Finset.mem_range] at hu
      have hb1 := choose_M_add_u_mod_p (p := p) (r := r) (u := u) hp hu
      set x : ℚ := (((M + u).choose u : ℕ) : ℚ)
      have hrew : c u - 1 = (x - 1) * (x ^ 2 + x + 1) := by simp only [c, x]; ring
      rw [hrew]
      have hx0 : PDiv p 0 (x ^ 2 + x + 1) :=
        PDiv.of_int_eq ((((M + u).choose u : ℤ)) ^ 2 + ((M + u).choose u : ℤ) + 1)
          (by simp only [x]; push_cast; ring)
      exact hb1.mul_zero hx0
    have hM_pdiv : PDiv p 1 (M : ℚ) := (PDiv.natCast_pow_p p (r - 1)).mono (by omega)
    simpa using h1.add hp hM_pdiv
  have hpartB : PDiv p 3 (∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
      3 * (N : ℚ) * c u * (H j / (j : ℚ) ^ 3)) := by
    have hfact : (∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
        3 * (N : ℚ) * c u * (H j / (j : ℚ) ^ 3)) =
        (3 * (N : ℚ)) * (∑ u ∈ Finset.range M, c u) *
          (∑ j ∈ Finset.Ico 1 p, H j / (j : ℚ) ^ 3) := by
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfact]
    have h3N : PDiv p 2 (3 * (N : ℚ)) :=
      (PDiv.intCast p 3).zero_mul ((PDiv.natCast_pow_p p r).mono (by omega))
    have hHsum0 : PDiv p 0 (∑ j ∈ Finset.Ico 1 p, H j / (j : ℚ) ^ 3) := by
      apply PDiv.sum hp
      intro j hj; rw [Finset.mem_Ico] at hj
      have hH0 : PDiv p 0 (H j) := PDiv.sum hp _ _ fun s hs => by
        rw [Finset.mem_Ico] at hs
        exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega))
      have hcj : Nat.Coprime j p := coprime_of_not_dvd hp (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
      have := hH0.div_nat_coprime (hcj.pow_left 3)
      simpa [Nat.cast_pow] using this
    exact (h3N.mul hsum_c).mul_zero hHsum0
  have hpartA : PDiv p 3 (∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
      c u * (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3) := by
    apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
    have hpair : (∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
        c u * (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3) =
        ∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
          c (M - 1 - u) * (((N - (p * u + j) : ℕ) : ℚ)⁻¹) ^ 3 := by
      refine Finset.sum_bij (fun u _ => M - 1 - u)
        (fun u hu => Finset.mem_range.mpr (by rw [Finset.mem_range] at hu; omega))
        (fun a ha b hb hab => by rw [Finset.mem_range] at ha hb; omega)
        (fun u hu => ⟨M - 1 - u, Finset.mem_range.mpr (by rw [Finset.mem_range] at hu; omega), by
          rw [Finset.mem_range] at hu; omega⟩) ?_
      intro u hu
      rw [Finset.mem_range] at hu
      refine Finset.sum_bij (fun j _ => p - j)
        (fun j hj => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega))
        (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
        (fun j hj => ⟨p - j, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by
          rw [Finset.mem_Ico] at hj; omega⟩) ?_
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hM1 : 1 ≤ M := Nat.one_le_pow _ _ hp.pos
      have hu_inv : M - 1 - (M - 1 - u) = u := by omega
      have h1 : p * (M - 1 - u) + p * u + p = N := by
        have : (M - 1 - u) + u + 1 = M := by omega
        calc p * (M - 1 - u) + p * u + p = p * ((M - 1 - u) + u + 1) := by ring
          _ = p * M := by rw [this]
          _ = N := hNM.symm
      have heq_idx : N - (p * (M - 1 - u) + (p - j)) = p * u + j := by omega
      rw [hu_inv, heq_idx]
    have h2 : (2 : ℚ) * (∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
          c u * (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3) =
        (∑ u ∈ Finset.range M, c u * ∑ j ∈ Finset.Ico 1 p,
          ((((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 + (((N - (p * u + j) : ℕ) : ℚ)⁻¹) ^ 3)) +
        (∑ u ∈ Finset.range M, (c (M - 1 - u) - c u) *
          ∑ j ∈ Finset.Ico 1 p, (((N - (p * u + j) : ℕ) : ℚ)⁻¹) ^ 3) := by
      rw [two_mul]
      conv_lhs => arg 2; rw [hpair]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Nat.cast_ofNat, h2]
    -- Second sum: (c(M-1-u) - c u) has PDiv p 2, inner sum has PDiv p 1
    have hSum2 : PDiv p 3 (∑ u ∈ Finset.range M, (c (M - 1 - u) - c u) *
        ∑ j ∈ Finset.Ico 1 p, (((N - (p * u + j) : ℕ) : ℚ)⁻¹) ^ 3) := by
      apply PDiv.sum hp
      intro u hu
      rw [Finset.mem_range] at hu
      have hcsymm : PDiv p 2 (c (M - 1 - u) - c u) := by
        have h1 := choose_M_add_u_symm (p := p) (r := r) (u := u) hp hp5 hr hu
        have hidx : M + (M - 1 - u) = 2 * M - 1 - u := by omega
        set x : ℚ := (((2 * M - 1 - u).choose (M - 1 - u) : ℕ) : ℚ)
        set y : ℚ := (((M + u).choose u : ℕ) : ℚ)
        have hrew : c (M - 1 - u) - c u = (x - y) * (x ^ 2 + x * y + y ^ 2) := by
          simp only [c, x, y, hidx]; ring
        rw [hrew]
        have hxy0 : PDiv p 0 (x ^ 2 + x * y + y ^ 2) :=
          PDiv.of_int_eq ((((2 * M - 1 - u).choose (M - 1 - u) : ℤ)) ^ 2 +
            ((2 * M - 1 - u).choose (M - 1 - u) : ℤ) * ((M + u).choose u : ℤ) +
            (((M + u).choose u : ℤ)) ^ 2) (by simp only [x, y]; push_cast; ring)
        exact h1.mul_zero hxy0
      have hinner_odd : PDiv p 1 (∑ j ∈ Finset.Ico 1 p, (((N - (p * u + j) : ℕ) : ℚ)⁻¹) ^ 3) := by
        have hH3_1 : PDiv p 1 (∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 3) := by
          rw [← USet_one_eq_Ico hp]
          exact sum_USet_inv_pow_odd hp hp5 (le_refl 1) ⟨1, by norm_num⟩
        have hdiff_j : PDiv p 1 ((∑ j ∈ Finset.Ico 1 p, (((N - (p * u + j) : ℕ) : ℚ)⁻¹) ^ 3) +
            ∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 3) := by
          rw [← Finset.sum_add_distrib]
          apply PDiv.sum hp
          intro j hj
          rw [Finset.mem_Ico] at hj
          have hlt : p * u + j < N := by
            rw [hNM]
            calc p * u + j < p * u + p := by omega
              _ = p * (u + 1) := by ring
              _ ≤ p * M := Nat.mul_le_mul_left p (by omega)
          have hk0 : ((N - (p * u + j) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsub_eq : ((N - (p * u + j) : ℕ) : ℚ) + (j : ℚ) = (p : ℚ) * ((M - u : ℕ) : ℚ) := by
            have hnat : N - (p * u + j) + j = p * (M - u) := by
              rw [hNM, Nat.mul_sub_left_distrib]; omega
            exact_mod_cast hnat
          have hrew : (((N - (p * u + j) : ℕ) : ℚ)⁻¹) ^ 3 + ((j : ℚ)⁻¹) ^ 3 =
              (p : ℚ) * (((M - u : ℕ) : ℚ) * (((N - (p * u + j) : ℕ) : ℚ) ^ 2 -
                ((N - (p * u + j) : ℕ) : ℚ) * (j : ℚ) + (j : ℚ) ^ 2)) /
                (((j ^ 3 * (N - (p * u + j)) ^ 3 : ℕ) : ℚ)) := by
            push_cast
            field_simp [hk0, hj0]
            have hsum3 : ((N - (p * u + j) : ℕ) : ℚ) ^ 3 + (j : ℚ) ^ 3 =
                (((N - (p * u + j) : ℕ) : ℚ) + (j : ℚ)) *
                (((N - (p * u + j) : ℕ) : ℚ) ^ 2 -
                  ((N - (p * u + j) : ℕ) : ℚ) * (j : ℚ) + (j : ℚ) ^ 2) := by ring
            linear_combination hsum3 +
              (((N - (p * u + j) : ℕ) : ℚ) ^ 2 -
                ((N - (p * u + j) : ℕ) : ℚ) * (j : ℚ) + (j : ℚ) ^ 2) * hsub_eq
          rw [hrew]
          have hcj : Nat.Coprime j p := coprime_of_not_dvd hp (fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega)
          have hck : Nat.Coprime (N - (p * u + j)) p := by
            apply coprime_of_not_dvd hp
            intro hd
            have hnat : N - (p * u + j) + j = p * (M - u) := by
              rw [hNM, Nat.mul_sub_left_distrib]; omega
            have hdj : p ∣ j := (Nat.dvd_add_right hd).mp (hnat.symm ▸ dvd_mul_right p (M - u))
            have := Nat.le_of_dvd (by omega) hdj; omega
          have hpoly : PDiv p 0 (((M - u : ℕ) : ℚ) * (((N - (p * u + j) : ℕ) : ℚ) ^ 2 -
              ((N - (p * u + j) : ℕ) : ℚ) * (j : ℚ) + (j : ℚ) ^ 2)) :=
            PDiv.of_int_eq (((M - u : ℕ) : ℤ) * (((N - (p * u + j) : ℕ) : ℤ) ^ 2 -
              ((N - (p * u + j) : ℕ) : ℤ) * (j : ℤ) + (j : ℤ) ^ 2)) (by push_cast; ring)
          exact ((PDiv.p p).mul_zero hpoly).div_nat_coprime
            ((hcj.pow_left 3).mul_left (hck.pow_left 3))
        simpa using hdiff_j.sub hp hH3_1
      exact hcsymm.mul hinner_odd
    -- First sum: pull out N = p^r (PDiv p 2), remaining sum mod p is M * (-3 * ∑ j^(-4)) = 0 mod p
    have hSum1 : PDiv p 3 (∑ u ∈ Finset.range M, c u * ∑ j ∈ Finset.Ico 1 p,
        ((((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 + (((N - (p * u + j) : ℕ) : ℚ)⁻¹) ^ 3)) := by
      let F : ℕ → ℕ → ℚ := fun u j =>
        ((N : ℚ) ^ 2 - 3 * (N : ℚ) * ((p * u + j : ℕ) : ℚ) +
          3 * ((p * u + j : ℕ) : ℚ) ^ 2) /
          ((((p * u + j) ^ 3 * (N - (p * u + j)) ^ 3 : ℕ) : ℚ))
      have hrew1 : (∑ u ∈ Finset.range M, c u * ∑ j ∈ Finset.Ico 1 p,
          ((((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 + (((N - (p * u + j) : ℕ) : ℚ)⁻¹) ^ 3)) =
          (N : ℚ) * ∑ u ∈ Finset.range M, c u * ∑ j ∈ Finset.Ico 1 p, F u j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_range] at hu
        rw [← mul_assoc, mul_comm (N : ℚ) (c u), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hlt : p * u + j < N := by
          rw [hNM]
          calc p * u + j < p * u + p := by omega
            _ = p * (u + 1) := by ring
            _ ≤ p * M := Nat.mul_le_mul_left p (by omega)
        have ha0 : ((p * u + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hb0 : ((N - (p * u + j) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsub : ((N - (p * u + j) : ℕ) : ℚ) = (N : ℚ) - ((p * u + j : ℕ) : ℚ) := by
          exact_mod_cast Nat.cast_sub (by omega : p * u + j ≤ N)
        simp only [F]
        rw [inv_pow, inv_pow, Nat.cast_mul,
            show (((p * u + j) ^ 3 : ℕ) : ℚ) = ((p * u + j : ℕ) : ℚ) ^ 3 from Nat.cast_pow _ 3,
            show (((N - (p * u + j)) ^ 3 : ℕ) : ℚ) = ((N - (p * u + j) : ℕ) : ℚ) ^ 3 from Nat.cast_pow _ 3]
        field_simp [ha0, hb0]
        rw [hsub]; ring
      rw [hrew1]
      have hN2 : PDiv p 2 (N : ℚ) := (PDiv.natCast_pow_p p r).mono (by omega)
      suffices h1 : PDiv p 1 (∑ u ∈ Finset.range M, c u * ∑ j ∈ Finset.Ico 1 p, F u j) by
        exact hN2.mul h1
      -- Show ∑ u, c u * ∑ j, F u j ≡ M * (-3 * ∑ j, j^(-4)) ≡ 0 (mod p)
      have happroxF : PDiv p 1 ((∑ u ∈ Finset.range M, c u * ∑ j ∈ Finset.Ico 1 p, F u j) -
          (M : ℚ) * (-3 * ∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 4)) := by
        have hMconst : (M : ℚ) * (-3 * ∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 4) =
            ∑ _u ∈ Finset.range M, (-3 * ∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 4) := by simp
        rw [hMconst, ← Finset.sum_sub_distrib]
        apply PDiv.sum hp
        intro u hu
        rw [Finset.mem_range] at hu
        have hcu1 : PDiv p 1 (c u - 1) := by
          have hb1 := choose_M_add_u_mod_p (p := p) (r := r) (u := u) hp hu
          set x : ℚ := (((M + u).choose u : ℕ) : ℚ)
          have hrew : c u - 1 = (x - 1) * (x ^ 2 + x + 1) := by simp only [c, x]; ring
          rw [hrew]
          exact hb1.mul_zero (PDiv.of_int_eq ((((M + u).choose u : ℤ)) ^ 2 +
            ((M + u).choose u : ℤ) + 1) (by simp only [x]; push_cast; ring))
        have hFdiff : PDiv p 1 ((∑ j ∈ Finset.Ico 1 p, F u j) -
            (-3 * ∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 4)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply PDiv.sum hp
          intro j hj
          rw [Finset.mem_Ico] at hj
          have hlt : p * u + j < N := by
            rw [hNM]
            calc p * u + j < p * u + p := by omega
              _ = p * (u + 1) := by ring
              _ ≤ p * M := Nat.mul_le_mul_left p (by omega)
          set a : ℕ := p * u + j
          set b : ℕ := N - a
          have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hca : Nat.Coprime a p := coprime_of_not_dvd hp (fun hd => by
            have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p u)).mp hd); omega)
          have hcb : Nat.Coprime b p := coprime_of_not_dvd hp (fun hd => by
            have h1 : b + a = N := Nat.sub_add_cancel (by omega)
            have hpa : p ∣ a := (Nat.dvd_add_right hd).mp (h1.symm ▸ dvd_pow_self p (by omega))
            have := hca.gcd_eq_one
            have h2 := Nat.dvd_gcd hpa (dvd_refl p); rw [this] at h2; exact hp.not_dvd_one h2)
          have hcj : Nat.Coprime j p := coprime_of_not_dvd hp (fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega)
          have hrewF : F u j - (-3 * ((j : ℚ)⁻¹) ^ 4) =
              (((N : ℚ) ^ 2 - 3 * (N : ℚ) * (a : ℚ) + 3 * (a : ℚ) ^ 2) * (j : ℚ) ^ 4 +
                3 * (a : ℚ) ^ 3 * (b : ℚ) ^ 3) / (((a ^ 3 * b ^ 3 * j ^ 4 : ℕ) : ℚ)) := by
            change (((N : ℚ) ^ 2 - 3 * (N : ℚ) * (a : ℚ) + 3 * (a : ℚ) ^ 2) /
                (((a ^ 3 * b ^ 3 : ℕ) : ℚ))) - (-3 * ((j : ℚ)⁻¹) ^ 4) = _
            rw [inv_pow]
            simp only [Nat.cast_mul, Nat.cast_pow]
            field_simp [ha0, hb0, hj0]
            ring
          rw [hrewF]
          have hnum_dvd : (p : ℤ) ∣ (((N : ℤ) ^ 2 - 3 * (N : ℤ) * (a : ℤ) + 3 * (a : ℤ) ^ 2) *
              (j : ℤ) ^ 4 + 3 * (a : ℤ) ^ 3 * (b : ℤ) ^ 3) := by
            have hN_z : (p : ℤ) ∣ (N : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : r ≠ 0)
            have ha_z : (a : ℤ) = (p : ℤ) * (u : ℤ) + (j : ℤ) := by simp only [a]; push_cast; ring
            have hb_z : (b : ℤ) = (N : ℤ) - (a : ℤ) := by
              exact_mod_cast Nat.cast_sub (by omega : a ≤ N)
            rw [hb_z]
            rcases hN_z with ⟨n0, hn0⟩
            rw [hn0, ha_z]
            refine ⟨(n0 ^ 2 * (p : ℤ) - 3 * n0 * ((p : ℤ) * (u : ℤ) + (j : ℤ))) * (j : ℤ) ^ 4 +
              3 * ((p : ℤ) * (u : ℤ) ^ 2 + 2 * (u : ℤ) * (j : ℤ)) * (j : ℤ) ^ 4 +
              3 * ((p : ℤ) * (u : ℤ) + (j : ℤ)) ^ 3 *
                ((p : ℤ) ^ 2 * n0 ^ 3 - 3 * (p : ℤ) * n0 ^ 2 * ((p : ℤ) * (u : ℤ) + (j : ℤ)) +
                  3 * n0 * ((p : ℤ) * (u : ℤ) + (j : ℤ)) ^ 2) -
              3 * ((p : ℤ) ^ 5 * (u : ℤ) ^ 6 + 6 * (p : ℤ) ^ 4 * (u : ℤ) ^ 5 * (j : ℤ) +
                15 * (p : ℤ) ^ 3 * (u : ℤ) ^ 4 * (j : ℤ) ^ 2 +
                20 * (p : ℤ) ^ 2 * (u : ℤ) ^ 3 * (j : ℤ) ^ 3 +
                15 * (p : ℤ) * (u : ℤ) ^ 2 * (j : ℤ) ^ 4 + 6 * (u : ℤ) * (j : ℤ) ^ 5), ?_⟩
            ring
          have hnum : PDiv p 1 ((((N : ℚ) ^ 2 - 3 * (N : ℚ) * (a : ℚ) + 3 * (a : ℚ) ^ 2) *
              (j : ℚ) ^ 4 + 3 * (a : ℚ) ^ 3 * (b : ℚ) ^ 3)) := by
            have := PDiv.intCast_pow_dvd (k := 1) (by simpa using hnum_dvd)
            simpa using this
          exact hnum.div_nat_coprime (((hca.pow_left 3).mul_left (hcb.pow_left 3)).mul_left (hcj.pow_left 4))
        have hF0 : PDiv p 0 (∑ j ∈ Finset.Ico 1 p, F u j) := by
          have hsum40 : PDiv p 0 (-3 * ∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 4) :=
            (PDiv.intCast p (-3)).zero_mul (PDiv.sum hp _ _ fun j hj => by
              rw [Finset.mem_Ico] at hj
              simpa using (PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
                have := Nat.le_of_dvd (by omega) hd; omega))).pow 4)
          simpa using (hFdiff.mono (Nat.zero_le 1)).add hp hsum40
        have hrew : c u * (∑ j ∈ Finset.Ico 1 p, F u j) -
            (-3 * ∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 4) =
            (c u - 1) * (∑ j ∈ Finset.Ico 1 p, F u j) +
            ((∑ j ∈ Finset.Ico 1 p, F u j) - (-3 * ∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 4)) := by
          ring
        rw [hrew]
        exact (hcu1.mul_zero hF0).add hp hFdiff
      have hMterm : PDiv p 1 ((M : ℚ) * (-3 * ∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 4)) := by
        have hM1 : PDiv p 1 (M : ℚ) := (PDiv.natCast_pow_p p (r - 1)).mono (by omega)
        have hsum40 : PDiv p 0 (-3 * ∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 4) :=
          (PDiv.intCast p (-3)).zero_mul (PDiv.sum hp _ _ fun j hj => by
            rw [Finset.mem_Ico] at hj
            simpa using (PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
              have := Nat.le_of_dvd (by omega) hd; omega))).pow 4)
        exact hM1.mul_zero hsum40
      simpa using happroxF.add hp hMterm
    exact hSum1.add hp hSum2
  have hmain : PDiv p 3 (∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
      (c u * (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 + 3 * (N : ℚ) * c u * (H j / (j : ℚ) ^ 3))) := by
    have hsplit : (∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
        (c u * (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3 + 3 * (N : ℚ) * c u * (H j / (j : ℚ) ^ 3))) =
        (∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p, c u * (((p * u + j : ℕ) : ℚ)⁻¹) ^ 3) +
        (∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
          3 * (N : ℚ) * c u * (H j / (j : ℚ) ^ 3)) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit]
    exact hpartA.add hp hpartB
  simpa using happrox.add hp hmain

-- ============================================================
-- Step 8: S_div via v_p(u) classification
-- ============================================================

private lemma choose_M_add_u_sub_one_pdiv {p r u : ℕ} (hp : p.Prime)
    (hu1 : 1 ≤ u) (huM : u < p ^ (r - 1)) :
    PDiv p (r - 1 - padicValNat p u) ((((p ^ (r - 1) + u - 1).choose u : ℕ) : ℚ)) := by
  rw [choose_add_sub_one_eq_mul_choose_add (p ^ (r - 1)) u hu1]
  have h1 := div_M_by_lt_pdiv hp hu1 huM
  exact h1.mul_zero (PDiv.natCast p _)

private lemma choose_M_add_u_sub_one_top_expand {p r m : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    (hm1 : 1 ≤ m) (hmp : m < p) :
    let u := m * p ^ (r - 2)
    PDiv p 2 ((((p ^ (r - 1) + u - 1).choose (u - 1) : ℕ) : ℚ) -
      (1 + (p : ℚ) * ∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹)) := by
  intro u
  set M := p ^ (r - 1)
  have hu1 : 1 ≤ u := Nat.mul_pos (by omega) (pow_pos hp.pos (r - 2))
  have hMpow : M = p * p ^ (r - 2) := by
    simp only [M]; conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm]
  have huM : u < M := by
    rw [hMpow]
    exact Nat.mul_lt_mul_of_pos_right hmp (pow_pos hp.pos (r - 2))
  rw [show M + u - 1 = M + (u - 1) by omega, choose_add_eq_prod, show u - 1 + 1 = u by omega]
  let S := Finset.Ico 1 u
  let S1 := S.filter (fun i => p ^ (r - 2) ∣ i)
  let S2f := S.filter (fun i => ¬ p ^ (r - 2) ∣ i)
  have hsplit : (∏ i ∈ S, (1 + (M : ℚ) / (i : ℚ))) =
      (∏ i ∈ S1, (1 + (M : ℚ) / (i : ℚ))) * (∏ i ∈ S2f, (1 + (M : ℚ) / (i : ℚ))) :=
    (Finset.prod_filter_mul_prod_filter_not S _ _).symm
  rw [hsplit]
  have hP2 : PDiv p 2 ((∏ i ∈ S2f, (1 + (M : ℚ) / (i : ℚ))) - 1) := by
    apply prod_one_add_sub_one hp
    intro i hi
    simp only [S2f, S, Finset.mem_filter, Finset.mem_Ico] at hi
    have : Fact p.Prime := ⟨hp⟩
    have hv : padicValNat p i < r - 2 := by
      by_contra hge
      exact hi.2 (dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd)
    exact (div_M_by_lt_pdiv hp hi.1.1 (by omega)).mono (by omega)
  have hP1_eq : (∏ i ∈ S1, (1 + (M : ℚ) / (i : ℚ))) =
      ∏ j ∈ Finset.Ico 1 m, (1 + (p : ℚ) / (j : ℚ)) := by
    have hqpos : 0 < p ^ (r - 2) := pow_pos hp.pos (r - 2)
    refine Finset.prod_bij (fun i _ => i / p ^ (r - 2)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S1, S, Finset.mem_filter, Finset.mem_Ico] at hi
      rw [Finset.mem_Ico]
      rcases hi.2 with ⟨j, rfl⟩
      rw [Nat.mul_div_cancel_left j hqpos]
      have hj1 : 1 ≤ j := by
        by_contra h0; have hj0 : j = 0 := by omega
        rw [hj0, mul_zero] at hi; exact absurd hi.1.1 (by norm_num)
      have hjm : j < m := by
        by_contra hge
        have : u ≤ p ^ (r - 2) * j := by
          simp only [u]; rw [mul_comm m]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      exact ⟨hj1, hjm⟩
    · intro a ha b hb hab
      simp only [S1, S, Finset.mem_filter] at ha hb
      rcases ha.2 with ⟨ja, rfl⟩; rcases hb.2 with ⟨jb, rfl⟩
      rw [Nat.mul_div_cancel_left _ hqpos, Nat.mul_div_cancel_left _ hqpos] at hab
      rw [hab]
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨p ^ (r - 2) * j, ?_, Nat.mul_div_cancel_left j hqpos⟩
      simp only [S1, S, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.mul_pos hqpos (by omega), ?_⟩, dvd_mul_right _ _⟩
      simp only [u]; rw [mul_comm m]; exact Nat.mul_lt_mul_of_pos_left hj.2 hqpos
    · intro i hi
      simp only [S1, S, Finset.mem_filter, Finset.mem_Ico] at hi
      rcases hi.2 with ⟨j, rfl⟩
      rw [Nat.mul_div_cancel_left j hqpos]
      have hq0 : ((p ^ (r - 2) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
      have hMq : (M : ℚ) = (p : ℚ) * ((p ^ (r - 2) : ℕ) : ℚ) := by exact_mod_cast hMpow
      rw [hMq, Nat.cast_mul]; congr 1; field_simp [hq0]
  have hf1 : ∀ j ∈ Finset.Ico 1 m, PDiv p 1 ((p : ℚ) / (j : ℚ)) := by
    intro j hj; rw [Finset.mem_Ico] at hj
    exact (PDiv.p p).div_nat_coprime
      (coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega))
  have hP1 : PDiv p 2 ((∏ i ∈ S1, (1 + (M : ℚ) / (i : ℚ))) -
      (1 + (p : ℚ) * ∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹)) := by
    rw [hP1_eq]
    have hlin := prod_one_add_sub_linear hp (Finset.Ico 1 m) (fun j => (p : ℚ) / (j : ℚ)) hf1
    have hsum : (∑ j ∈ Finset.Ico 1 m, (p : ℚ) / (j : ℚ)) =
        (p : ℚ) * ∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum] at hlin
    simpa [sub_sub] using hlin
  set X := ∏ i ∈ S1, (1 + (M : ℚ) / (i : ℚ))
  set Y := ∏ i ∈ S2f, (1 + (M : ℚ) / (i : ℚ))
  have hX0 : PDiv p 0 X := by
    rw [show X = ∏ j ∈ Finset.Ico 1 m, (1 + (p : ℚ) / (j : ℚ)) from hP1_eq]
    exact PDiv.prod_zero _ _ fun j hj => (PDiv.intCast p 1).add hp ((hf1 j hj).mono (Nat.zero_le 1))
  have hrew : X * Y - (1 + (p : ℚ) * ∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹) =
      X * (Y - 1) + (X - (1 + (p : ℚ) * ∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹)) := by ring
  rw [hrew]
  exact (hX0.zero_mul hP2).add hp hP1

private lemma S_div_v_le {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (_hr : 2 ≤ r) :
    PDiv p (3 * r + 3)
      (∑ u ∈ (Finset.Ico 1 (p ^ (r - 1))).filter (fun u => padicValNat p u + 4 ≤ r),
        (((p ^ (r - 1) + u - 1).choose u : ℕ) : ℚ) ^ 3 * ((PProd p r u) ^ 3 - 1)) := by
  apply PDiv.sum hp
  intro u hu
  rw [Finset.mem_filter, Finset.mem_Ico] at hu
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p u
  rcases (pow_padicValNat_dvd (p := p) (n := u)) with ⟨m, hm⟩
  have hb : PDiv p (r - 1 - v) ((((p ^ (r - 1) + u - 1).choose u : ℕ) : ℚ)) :=
    choose_M_add_u_sub_one_pdiv hp hu.1.1 hu.1.2
  have hP1 : PDiv p (r + 2 + 2 * v) (PProd p r u - 1) := by
    rw [show u = m * p ^ v by rw [hm, mul_comm]]
    exact PProd_sub_one_bound hp hp5 (by omega)
  have hP3 : PDiv p (r + 2 + 2 * v) ((PProd p r u) ^ 3 - 1) := by
    have hrew : (PProd p r u) ^ 3 - 1 =
        (PProd p r u - 1) * ((PProd p r u - 1) ^ 2 + 3 * (PProd p r u - 1) + 3) := by ring
    rw [hrew]
    have h0 : PDiv p 0 ((PProd p r u - 1) ^ 2 + 3 * (PProd p r u - 1) + 3) := by
      have hp0 := hP1.mono (Nat.zero_le _)
      have hp02 : PDiv p 0 ((PProd p r u - 1) ^ 2) := by simpa using hp0.pow 2
      exact (hp02.add hp ((PDiv.intCast p 3).zero_mul hp0)).add hp (PDiv.intCast p 3)
    exact hP1.mul_zero h0
  exact ((hb.pow 3).mul hP3).mono (by omega)

private lemma S_div_v_sub3 {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    PDiv p (3 * r + 3)
      (∑ u ∈ (Finset.Ico 1 (p ^ (r - 1))).filter (fun u => padicValNat p u + 3 = r),
        (((p ^ (r - 1) + u - 1).choose u : ℕ) : ℚ) ^ 3 * ((PProd p r u) ^ 3 - 1)) := by
  by_cases hr3 : r < 3
  · have hemp : (Finset.Ico 1 (p ^ (r - 1))).filter (fun u => padicValNat p u + 3 = r) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]; exact PDiv.zero p (3 * r + 3)
  push Not at hr3
  set M := p ^ (r - 1)
  set v := r - 3
  let Fset := (Finset.Ico 1 M).filter (fun u => padicValNat p u + 3 = r)
  let b : ℕ → ℚ := fun u => (((M + u - 1).choose u : ℕ) : ℚ)
  have : Fact p.Prime := ⟨hp⟩
  have hinv : ∀ u ∈ Fset, M - u ∈ Fset := by
    intro u hu
    simp only [Fset, Finset.mem_filter, Finset.mem_Ico] at hu ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hv_u : padicValNat p u = v := by omega
    have hM_dvd : p ^ (v + 1) ∣ M := pow_dvd_pow p (by omega)
    have hu_dvd : p ^ v ∣ u := hv_u ▸ pow_padicValNat_dvd
    have hsub_dvd : p ^ v ∣ M - u := by
      have : p ^ v ∣ M := pow_dvd_pow p (by omega)
      exact Nat.dvd_sub this hu_dvd
    have hnot : ¬ p ^ (v + 1) ∣ M - u := by
      intro hd
      have hadd : M - u + u = M := Nat.sub_add_cancel (by omega)
      have hu1 : p ^ (v + 1) ∣ u := (Nat.dvd_add_right hd).mp (hadd.symm ▸ hM_dvd)
      have := (padicValNat_dvd_iff_le (by omega : u ≠ 0)).mp hu1
      omega
    have hge : v ≤ padicValNat p (M - u) :=
      (padicValNat_dvd_iff_le (by omega : M - u ≠ 0)).mp hsub_dvd
    have hlt : padicValNat p (M - u) < v + 1 := by
      by_contra hcontra
      exact hnot (dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd)
    omega
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  have hpair : (∑ u ∈ Fset, b u ^ 3 * ((PProd p r u) ^ 3 - 1)) =
      ∑ u ∈ Fset, b (M - u) ^ 3 * ((PProd p r (M - u)) ^ 3 - 1) := by
    refine Finset.sum_bij (fun u _ => M - u) hinv
      (fun a ha b hb hab => by
        simp only [Fset, Finset.mem_filter, Finset.mem_Ico] at ha hb; omega)
      (fun u hu => ⟨M - u, hinv u hu, by
        simp only [Fset, Finset.mem_filter, Finset.mem_Ico] at hu; omega⟩)
      (fun u hu => by
        simp only [Fset, Finset.mem_filter, Finset.mem_Ico] at hu
        rw [Nat.sub_sub_self (by omega)])
  have h2 : (2 : ℚ) * (∑ u ∈ Fset, b u ^ 3 * ((PProd p r u) ^ 3 - 1)) =
      ∑ u ∈ Fset, (b u ^ 3 * ((PProd p r u) ^ 3 - 1) +
        b (M - u) ^ 3 * ((PProd p r (M - u)) ^ 3 - 1)) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
  rw [Nat.cast_ofNat, h2]
  apply PDiv.sum hp
  intro u hu
  have hum := hu
  simp only [Fset, Finset.mem_filter, Finset.mem_Ico] at hum
  have hv_u : padicValNat p u = v := by omega
  rcases (pow_padicValNat_dvd (p := p) (n := u)) with ⟨m, hm⟩
  rw [hv_u] at hm
  have hMu : M - u = (p ^ 2 - m) * p ^ v := by
    have hM_eq : M = p ^ 2 * p ^ v := by
      simp only [M, v]; rw [← pow_add, show 2 + (r - 3) = r - 1 by omega]
    have hmlt : m < p ^ 2 := by
      by_contra hge
      have : M ≤ u := by
        rw [hM_eq, hm, mul_comm (p ^ v)]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    rw [hM_eq, hm, mul_comm (p ^ v), ← Nat.mul_sub_right_distrib]
  have hcop_m : Nat.Coprime m p := by
    apply coprime_of_not_dvd hp
    intro hpm
    rcases hpm with ⟨c, hc⟩
    have hd1 : p ^ (v + 1) ∣ u := ⟨c, by rw [hm, hc, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le (by omega : u ≠ 0)).mp hd1
    omega
  have hm_lt : m < p ^ 2 := by
    have hM_eq : M = p ^ 2 * p ^ v := by
      simp only [M, v]; rw [← pow_add, show 2 + (r - 3) = r - 1 by omega]
    by_contra hge
    have : M ≤ u := by
      rw [hM_eq, hm, mul_comm (p ^ v)]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hm_pos : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm; linarith [hum.1.1]
  have hcop_pm : Nat.Coprime (p ^ 2 - m) p := by
    apply coprime_of_not_dvd hp
    intro hpd
    have hadd : p ^ 2 - m + m = p ^ 2 := Nat.sub_add_cancel (by omega)
    have hpm : p ∣ m := (Nat.dvd_add_right hpd).mp (hadd.symm ▸ dvd_pow_self p (by norm_num))
    have h1 := Nat.dvd_gcd hpm (dvd_refl p); rw [hcop_m.gcd_eq_one] at h1; exact hp.not_dvd_one h1
  -- (1) PDiv p (3*r - 4) (PProd p r u ^ 3 - 1)
  have hPu_1 : PDiv p (3 * r - 4) (PProd p r u - 1) := by
    have h := PProd_sub_one_bound (p := p) (r := r) (m := m) (v := v) hp hp5 (by omega)
    rw [show m * p ^ v = u by rw [hm, mul_comm]] at h
    exact h.mono (by omega)
  have hPu_3 : PDiv p (3 * r - 4) ((PProd p r u) ^ 3 - 1) := by
    have hrew : (PProd p r u) ^ 3 - 1 =
        (PProd p r u - 1) * ((PProd p r u - 1) ^ 2 + 3 * (PProd p r u - 1) + 3) := by ring
    rw [hrew]
    have hp0 := hPu_1.mono (Nat.zero_le _)
    have hp02 : PDiv p 0 ((PProd p r u - 1) ^ 2) := by simpa using hp0.pow 2
    have h0 := (hp02.add hp ((PDiv.intCast p 3).zero_mul hp0)).add hp (PDiv.intCast p 3)
    exact hPu_1.mul_zero h0
  -- (2) PDiv p (3*r - 3) ((PProd p r (M - u))^3 - (PProd p r u)^3)
  have hP_approx : ∀ k : ℕ, PDiv p (3 * r - 3)
      (2 * ((PProd p r (k * p ^ v)) ^ 3 - 1) +
        3 * (k : ℚ) ^ 2 * (p : ℚ) ^ (r + v + 1) * S2 p (v + 1)) := by
    intro k
    have hPk : PDiv p (3 * r - 4) (PProd p r (k * p ^ v) - 1) :=
      (PProd_sub_one_bound (p := p) (r := r) (m := k) (v := v) hp hp5 (by omega)).mono (by omega)
    have hPk_quad := PProd_quad_expand (p := p) (r := r) (u := k * p ^ v) hp hp5
    have hE1k : PDiv p (2 * v + 2) (E1 p (k * p ^ v)) := E1_pdiv_bound hp hp5
    have hUSet : USet p (k * p ^ v) 1 = USet p k (v + 1) := by
      simp only [USet, pow_succ, pow_zero, one_mul, mul_assoc]
    have hsq : PDiv p (v + 1) (∑ t ∈ USet p (k * p ^ v) 1, ((t : ℚ)⁻¹) ^ 2) := by
      rw [hUSet]
      have hb := (sum_USet_inv_sq_blocks (p := p) (m := k) (e := v + 1) hp hp5 (by omega)).mono
        (by omega : v + 1 ≤ 2 * (v + 1))
      have hmS2 : PDiv p (v + 1) ((k : ℚ) * S2 p (v + 1)) :=
        (PDiv.natCast p k).zero_mul (sum_USet_inv_sq hp hp5 (by omega))
      simpa using hb.add hp hmS2
    have hE2k : PDiv p (3 * r - 3)
        ((p : ℚ) ^ (2 * r) * ((E1 p (k * p ^ v)) ^ 2 -
          ∑ t ∈ USet p (k * p ^ v) 1, ((t : ℚ)⁻¹) ^ 2) / 2) := by
      have hdiff := ((hE1k.pow 2).mono (by omega : v + 1 ≤ 2 * (2 * v + 2))).sub hp hsq
      have hmul := ((PDiv.pow_p p (2 * r)).mul hdiff).div_nat_coprime (coprime_two_of_ge_five hp hp5)
      have hmul' : PDiv p (2 * r + (v + 1)) ((p : ℚ) ^ (2 * r) * ((E1 p (k * p ^ v)) ^ 2 -
          ∑ t ∈ USet p (k * p ^ v) 1, ((t : ℚ)⁻¹) ^ 2) / 2) := by
        simpa [Nat.cast_ofNat] using hmul
      exact hmul'.mono (by omega)
    have hPk_lin : PDiv p (3 * r - 3) (PProd p r (k * p ^ v) - 1 - (p : ℚ) ^ r * E1 p (k * p ^ v)) := by
      have := (hPk_quad.mono (by omega : 3 * r - 3 ≤ 3 * r)).add hp hE2k
      simpa [sub_add_cancel] using this
    have hPk3_lin : PDiv p (3 * r - 3)
        (((PProd p r (k * p ^ v)) ^ 3 - 1) - 3 * (p : ℚ) ^ r * E1 p (k * p ^ v)) := by
      have hrew : ((PProd p r (k * p ^ v)) ^ 3 - 1) - 3 * (p : ℚ) ^ r * E1 p (k * p ^ v) =
          3 * (PProd p r (k * p ^ v) - 1 - (p : ℚ) ^ r * E1 p (k * p ^ v)) +
          (PProd p r (k * p ^ v) - 1) ^ 2 * (PProd p r (k * p ^ v) + 2) := by ring
      rw [hrew]
      have hP0 : PDiv p 0 (PProd p r (k * p ^ v) + 2) := by
        have hp0 := (hPk.mono (Nat.zero_le _)).add hp (PDiv.intCast p 1)
        exact (by simpa using hp0 : PDiv p 0 (PProd p r (k * p ^ v))).add hp (PDiv.intCast p 2)
      exact ((PDiv.intCast p 3).zero_mul hPk_lin).add hp
        (((hPk.pow 2).mono (by omega)).mul_zero hP0)
    have hE1g := E1_cong_general (p := p) (m := k) (v := v) hp hp5
    have h3E1g : PDiv p (3 * r - 3) (3 * (p : ℚ) ^ r *
        (2 * E1 p (k * p ^ v) + (k : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * S2 p (v + 1))) := by
      have h3r : PDiv p r (3 * (p : ℚ) ^ r) := (PDiv.intCast p 3).zero_mul (PDiv.pow_p p r)
      exact (h3r.mul hE1g).mono (by omega)
    have hrew2 : 2 * ((PProd p r (k * p ^ v)) ^ 3 - 1) +
        3 * (k : ℚ) ^ 2 * (p : ℚ) ^ (r + v + 1) * S2 p (v + 1) =
        2 * (((PProd p r (k * p ^ v)) ^ 3 - 1) - 3 * (p : ℚ) ^ r * E1 p (k * p ^ v)) +
        3 * (p : ℚ) ^ r *
          (2 * E1 p (k * p ^ v) + (k : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) := by
      rw [show r + v + 1 = r + (v + 1) by omega, pow_add]; ring
    rw [hrew2]
    exact ((PDiv.intCast p 2).zero_mul hPk3_lin).add hp h3E1g
  have hP_diff : PDiv p (3 * r - 3) (((PProd p r (M - u)) ^ 3 - 1) - ((PProd p r u) ^ 3 - 1)) := by
    apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
    have h1 := hP_approx (p ^ 2 - m)
    have h2 := hP_approx m
    rw [← hMu] at h1
    rw [show m * p ^ v = u by rw [hm, mul_comm]] at h2
    have hsub := h1.sub hp h2
    have hsq_diff : PDiv p (3 * r - 3)
        (3 * ((((p ^ 2 - m : ℕ) : ℚ) ^ 2) - (m : ℚ) ^ 2) * (p : ℚ) ^ (r + v + 1) * S2 p (v + 1)) := by
      have hsq_p2 : PDiv p 2 ((((p ^ 2 - m : ℕ) : ℚ) ^ 2) - (m : ℚ) ^ 2) := by
        have hcast : ((p ^ 2 - m : ℕ) : ℚ) = (p : ℚ) ^ 2 - (m : ℚ) := by
          have := Nat.cast_sub (R := ℚ) (by omega : m ≤ p ^ 2); simpa using this
        rw [hcast]
        have hrew : ((p : ℚ) ^ 2 - (m : ℚ)) ^ 2 - (m : ℚ) ^ 2 =
            (p : ℚ) ^ 2 * ((p : ℚ) ^ 2 - 2 * (m : ℚ)) := by ring
        rw [hrew]
        exact (PDiv.pow_p p 2).mul_zero
          (PDiv.of_int_eq ((p : ℤ) ^ 2 - 2 * (m : ℤ)) (by push_cast; ring))
      have hS2 := sum_USet_inv_sq (p := p) (e := v + 1) hp hp5 (by omega)
      have hprod := (((PDiv.intCast p 3).zero_mul hsq_p2).mul (PDiv.pow_p p (r + v + 1))).mul hS2
      exact hprod.mono (by omega)
    have hrew : ((2 : ℕ) : ℚ) * (((PProd p r (M - u)) ^ 3 - 1) - ((PProd p r u) ^ 3 - 1)) =
        (2 * ((PProd p r (M - u)) ^ 3 - 1) +
          3 * ((p ^ 2 - m : ℕ) : ℚ) ^ 2 * (p : ℚ) ^ (r + v + 1) * S2 p (v + 1) -
        (2 * ((PProd p r u) ^ 3 - 1) +
          3 * (m : ℚ) ^ 2 * (p : ℚ) ^ (r + v + 1) * S2 p (v + 1))) -
        3 * ((((p ^ 2 - m : ℕ) : ℚ) ^ 2) - (m : ℚ) ^ 2) * (p : ℚ) ^ (r + v + 1) * S2 p (v + 1) := by
      push_cast; ring
    rw [hrew]
    exact hsub.sub hp hsq_diff
  -- (3) PDiv p 6 (b (M - u) ^ 3) and PDiv p 7 (b u ^ 3 + b (M - u) ^ 3)
  have hb_Mu_6 : PDiv p 6 (b (M - u) ^ 3) := by
    have hMu_mem := hinv u hu
    simp only [Fset, Finset.mem_filter, Finset.mem_Ico] at hMu_mem
    have h1 := choose_M_add_u_sub_one_pdiv hp hMu_mem.1.1 hMu_mem.1.2
    have h2 : r - 1 - padicValNat p (M - u) = 2 := by omega
    rw [h2] at h1
    simpa [b] using h1.pow 3
  have hb_mod : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < p ^ 2), Nat.Coprime k p →
      PDiv p 3 (b (k * p ^ v) - (p : ℚ) ^ 2 / (k : ℚ)) := by
    intro k hk1 hk2 hck
    have hku1 : 1 ≤ k * p ^ v := Nat.mul_pos (by omega) (pow_pos hp.pos v)
    have hkuM : k * p ^ v < M := by
      have hM_eq : M = p ^ 2 * p ^ v := by
        simp only [M, v]; rw [← pow_add, show 2 + (r - 3) = r - 1 by omega]
      rw [hM_eq]; exact Nat.mul_lt_mul_of_pos_right hk2 (pow_pos hp.pos v)
    simp only [b]
    rw [choose_add_sub_one_eq_mul_choose_add M (k * p ^ v) hku1]
    have hM_div : (M : ℚ) / ((k * p ^ v : ℕ) : ℚ) = (p : ℚ) ^ 2 / (k : ℚ) := by
      have hM_eq : M = p ^ 2 * p ^ v := by
        simp only [M, v]; rw [← pow_add, show 2 + (r - 3) = r - 1 by omega]
      have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hMq : (M : ℚ) = (p : ℚ) ^ 2 * (p : ℚ) ^ v := by exact_mod_cast hM_eq
      rw [hMq, Nat.cast_mul, Nat.cast_pow]; field_simp [hpv0]
    rw [hM_div]
    have hbin1 : PDiv p 1 ((((M + k * p ^ v - 1).choose (k * p ^ v - 1) : ℕ) : ℚ) - 1) := by
      rw [show M + k * p ^ v - 1 = M + (k * p ^ v - 1) by omega]
      exact choose_M_add_u_mod_p hp (by omega)
    have hrew : (p : ℚ) ^ 2 / (k : ℚ) *
        (((M + k * p ^ v - 1).choose (k * p ^ v - 1) : ℕ) : ℚ) - (p : ℚ) ^ 2 / (k : ℚ) =
        ((p : ℚ) ^ 2 * ((((M + k * p ^ v - 1).choose (k * p ^ v - 1) : ℕ) : ℚ) - 1)) /
          (k : ℚ) := by ring
    rw [hrew]
    exact ((PDiv.pow_p p 2).mul hbin1).div_nat_coprime hck
  have hb_sum_7 : PDiv p 7 (b u ^ 3 + b (M - u) ^ 3) := by
    have hbu_2 : PDiv p 2 (b u) := by
      have h1 := choose_M_add_u_sub_one_pdiv hp hum.1.1 hum.1.2
      rw [show r - 1 - padicValNat p u = 2 by omega] at h1
      exact h1
    have hbMu_2 : PDiv p 2 (b (M - u)) := by
      have hMu_mem := hinv u hu
      simp only [Fset, Finset.mem_filter, Finset.mem_Ico] at hMu_mem
      have h1 := choose_M_add_u_sub_one_pdiv hp hMu_mem.1.1 hMu_mem.1.2
      rw [show r - 1 - padicValNat p (M - u) = 2 by omega] at h1
      exact h1
    have hbu_3 : PDiv p 3 (b u - (p : ℚ) ^ 2 / (m : ℚ)) := by
      have := hb_mod m hm_pos hm_lt hcop_m
      rwa [show m * p ^ v = u by rw [hm, mul_comm]] at this
    have hbMu_3 : PDiv p 3 (b (M - u) - (p : ℚ) ^ 2 / ((p ^ 2 - m : ℕ) : ℚ)) := by
      have := hb_mod (p ^ 2 - m) (by omega) (by omega) hcop_pm
      rwa [← hMu] at this
    have hsum_3 : PDiv p 3 (b u + b (M - u)) := by
      have hfrac : PDiv p 3 ((p : ℚ) ^ 2 / (m : ℚ) + (p : ℚ) ^ 2 / ((p ^ 2 - m : ℕ) : ℚ)) := by
        have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpm0 : ((p ^ 2 - m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hadd : ((p ^ 2 - m : ℕ) : ℚ) + (m : ℚ) = (p : ℚ) ^ 2 := by
          have := Nat.sub_add_cancel (by omega : m ≤ p ^ 2); exact_mod_cast this
        have hrew : (p : ℚ) ^ 2 / (m : ℚ) + (p : ℚ) ^ 2 / ((p ^ 2 - m : ℕ) : ℚ) =
            (p : ℚ) ^ 4 / (((m * (p ^ 2 - m) : ℕ) : ℚ)) := by
          push_cast; field_simp [hm0, hpm0]
          have hadd' : (p : ℚ) ^ 2 * (((p ^ 2 - m : ℕ) : ℚ) + (m : ℚ)) = (p : ℚ) ^ 4 := by
            rw [hadd]; ring
          linarith
        rw [hrew]
        exact ((PDiv.pow_p p 4).mono (by omega)).div_nat_coprime (hcop_m.mul_left hcop_pm)
      have hrew : b u + b (M - u) =
          (b u - (p : ℚ) ^ 2 / (m : ℚ)) + (b (M - u) - (p : ℚ) ^ 2 / ((p ^ 2 - m : ℕ) : ℚ)) +
          ((p : ℚ) ^ 2 / (m : ℚ) + (p : ℚ) ^ 2 / ((p ^ 2 - m : ℕ) : ℚ)) := by ring
      rw [hrew]
      exact (hbu_3.add hp hbMu_3).add hp hfrac
    have hrew3 : b u ^ 3 + b (M - u) ^ 3 =
        (b u + b (M - u)) * (b u ^ 2 - b u * b (M - u) + b (M - u) ^ 2) := by ring
    rw [hrew3]
    have hquad4 : PDiv p 4 (b u ^ 2 - b u * b (M - u) + b (M - u) ^ 2) := by
      have h1 : PDiv p 4 (b u ^ 2) := by simpa using hbu_2.pow 2
      have h2 : PDiv p 4 (b (M - u) ^ 2) := by simpa using hbMu_2.pow 2
      exact (h1.sub hp (hbu_2.mul hbMu_2)).add hp h2
    exact hsum_3.mul hquad4
  -- Combine: b u^3 * (Pu^3 - 1) + b(M-u)^3 * (P(M-u)^3 - 1)
  have hcomb : b u ^ 3 * ((PProd p r u) ^ 3 - 1) +
      b (M - u) ^ 3 * ((PProd p r (M - u)) ^ 3 - 1) =
      (b u ^ 3 + b (M - u) ^ 3) * ((PProd p r u) ^ 3 - 1) +
      b (M - u) ^ 3 * (((PProd p r (M - u)) ^ 3 - 1) - ((PProd p r u) ^ 3 - 1)) := by ring
  rw [hcomb]
  have h1 : PDiv p (3 * r + 3) ((b u ^ 3 + b (M - u) ^ 3) * ((PProd p r u) ^ 3 - 1)) := by
    have hm := hb_sum_7.mul hPu_3
    rwa [show 7 + (3 * r - 4) = 3 * r + 3 by omega] at hm
  have h2 : PDiv p (3 * r + 3)
      (b (M - u) ^ 3 * (((PProd p r (M - u)) ^ 3 - 1) - ((PProd p r u) ^ 3 - 1))) := by
    have hm := hb_Mu_6.mul hP_diff
    rwa [show 6 + (3 * r - 3) = 3 * r + 3 by omega] at hm
  exact h1.add hp h2

private lemma S_div_v_sub2 {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    PDiv p (3 * r + 3)
      (∑ u ∈ (Finset.Ico 1 (p ^ (r - 1))).filter (fun u => padicValNat p u + 2 = r),
        (((p ^ (r - 1) + u - 1).choose u : ℕ) : ℚ) ^ 3 * ((PProd p r u) ^ 3 - 1)) := by
  set M := p ^ (r - 1)
  set q := p ^ (r - 2)
  have hMpow : M = p * q := by
    simp only [M, q]; conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm]
  have hqpos : 0 < q := pow_pos hp.pos (r - 2)
  let b : ℕ → ℚ := fun u => (((M + u - 1).choose u : ℕ) : ℚ)
  let H : ℕ → ℚ := fun m => ∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹
  have : Fact p.Prime := ⟨hp⟩
  -- Reindex the filter to m ∈ Ico 1 p via m ↦ m * q
  have hbij : (∑ u ∈ (Finset.Ico 1 M).filter (fun u => padicValNat p u + 2 = r),
      b u ^ 3 * ((PProd p r u) ^ 3 - 1)) =
      ∑ m ∈ Finset.Ico 1 p, b (m * q) ^ 3 * ((PProd p r (m * q)) ^ 3 - 1) := by
    refine Finset.sum_bij (fun u _ => u / q) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_Ico] at hu
      rw [Finset.mem_Ico]
      have hqu : q ∣ u := by
        have hv : padicValNat p u = r - 2 := by omega
        change p ^ (r - 2) ∣ u; rw [← hv]; exact pow_padicValNat_dvd
      rcases hqu with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m hqpos]
      have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hu; exact absurd hu.1.1 (by norm_num)
      have hmp : m < p := by
        by_contra hge
        have : M ≤ q * m := by rw [hMpow, mul_comm p]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      exact ⟨hm1, hmp⟩
    · intro u1 hu1 u2 hu2 heq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hu1 hu2
      have h1 : q ∣ u1 := by
        have hv : padicValNat p u1 = r - 2 := by omega
        change p ^ (r - 2) ∣ u1; rw [← hv]; exact pow_padicValNat_dvd
      have h2 : q ∣ u2 := by
        have hv : padicValNat p u2 = r - 2 := by omega
        change p ^ (r - 2) ∣ u2; rw [← hv]; exact pow_padicValNat_dvd
      rcases h1 with ⟨m1, rfl⟩; rcases h2 with ⟨m2, rfl⟩
      rw [Nat.mul_div_cancel_left _ hqpos, Nat.mul_div_cancel_left _ hqpos] at heq
      rw [heq]
    · intro m hm
      rw [Finset.mem_Ico] at hm
      refine ⟨m * q, ?_, Nat.mul_div_cancel m hqpos⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have hlt : m * q < M := by
        rw [hMpow]; exact Nat.mul_lt_mul_of_pos_right hm.2 hqpos
      have hv_mq : padicValNat p (m * q) = r - 2 := by
        have hm_nd : ¬ p ∣ m := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
        have hvm : padicValNat p m = 0 := padicValNat.eq_zero_of_not_dvd hm_nd
        rw [padicValNat.mul (by omega) hqpos.ne', hvm, zero_add]
        exact padicValNat.prime_pow (r - 2)
      exact ⟨⟨Nat.mul_pos (by omega) hqpos, hlt⟩, by omega⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_Ico] at hu
      have hqu : q ∣ u := by
        have hv : padicValNat p u = r - 2 := by omega
        change p ^ (r - 2) ∣ u; rw [← hv]; exact pow_padicValNat_dvd
      rw [Nat.div_mul_cancel hqu]
  rw [hbij]
  -- Helper: b(m*q) has PDiv p 1 and b(m*q)^3 ≡ (p/m)^3 * (1 + 3*p*H m) (mod p^5)
  have hb_pdiv1 : ∀ m ∈ Finset.Ico 1 p, PDiv p 1 (b (m * q)) := by
    intro m hm; rw [Finset.mem_Ico] at hm
    have hlt : m * q < M := by rw [hMpow]; exact Nat.mul_lt_mul_of_pos_right hm.2 hqpos
    have h1 := choose_M_add_u_sub_one_pdiv hp (Nat.mul_pos (by omega) hqpos) hlt
    have hv_mq : padicValNat p (m * q) = r - 2 := by
      have hm_nd : ¬ p ∣ m := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
      rw [padicValNat.mul (by omega) hqpos.ne', padicValNat.eq_zero_of_not_dvd hm_nd, zero_add]
      exact padicValNat.prime_pow (r - 2)
    rw [hv_mq, show r - 1 - (r - 2) = 1 by omega] at h1
    exact h1
  have hb3_mod5 : ∀ m ∈ Finset.Ico 1 p,
      PDiv p 5 (b (m * q) ^ 3 - (p : ℚ) ^ 3 * (1 + 3 * (p : ℚ) * H m) / ((m : ℚ) ^ 3)) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hcm : Nat.Coprime m p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hmq1 : 1 ≤ m * q := Nat.mul_pos (by omega) hqpos
    have hMdiv : (M : ℚ) / ((m * q : ℕ) : ℚ) = (p : ℚ) / (m : ℚ) := by
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
      have hMq : (M : ℚ) = (p : ℚ) * (q : ℚ) := by exact_mod_cast hMpow
      rw [hMq, Nat.cast_mul]; field_simp [hq0]
    have hbeq : b (m * q) = ((p : ℚ) / (m : ℚ)) *
        (((M + m * q - 1).choose (m * q - 1) : ℕ) : ℚ) := by
      simp only [b]
      rw [choose_add_sub_one_eq_mul_choose_add M (m * q) hmq1, hMdiv]
    set X : ℚ := (((M + m * q - 1).choose (m * q - 1) : ℕ) : ℚ)
    have hX2 : PDiv p 2 (X - (1 + (p : ℚ) * H m)) :=
      choose_M_add_u_sub_one_top_expand hp hr hm.1 hm.2
    have hX1 : PDiv p 1 (X - 1) := by
      have hH0 : PDiv p 0 (H m) := PDiv.sum hp _ _ fun j hj => by
        rw [Finset.mem_Ico] at hj
        exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega))
      have hpH : PDiv p 1 ((p : ℚ) * H m) := (PDiv.p p).mul_zero hH0
      have hrew : X - 1 = (X - (1 + (p : ℚ) * H m)) + (p : ℚ) * H m := by ring
      rw [hrew]
      exact (hX2.mono (by omega)).add hp hpH
    have hX3 : PDiv p 2 (X ^ 3 - (1 + 3 * (p : ℚ) * H m)) := by
      have hrew : X ^ 3 - (1 + 3 * (p : ℚ) * H m) =
          3 * (X - (1 + (p : ℚ) * H m)) + (X - 1) ^ 2 * (X + 2) := by ring
      rw [hrew]
      have hX0 : PDiv p 0 (X + 2) :=
        (PDiv.natCast p ((M + m * q - 1).choose (m * q - 1))).add hp (PDiv.intCast p 2)
      have hX12 : PDiv p 2 ((X - 1) ^ 2) := by simpa using hX1.pow 2
      exact ((PDiv.intCast p 3).zero_mul hX2).add hp (hX12.mul_zero hX0)
    rw [hbeq, mul_pow]
    have hrew : ((p : ℚ) / (m : ℚ)) ^ 3 * X ^ 3 -
        (p : ℚ) ^ 3 * (1 + 3 * (p : ℚ) * H m) / (m : ℚ) ^ 3 =
        ((p : ℚ) ^ 3 * (X ^ 3 - (1 + 3 * (p : ℚ) * H m))) / (((m ^ 3 : ℕ) : ℚ)) := by
      push_cast; ring
    rw [hrew]
    exact ((PDiv.pow_p p 3).mul hX3).div_nat_coprime (hcm.pow_left 3)
  have hb3_mod4 : ∀ m ∈ Finset.Ico 1 p,
      PDiv p 4 (b (m * q) ^ 3 - (p : ℚ) ^ 3 / ((m : ℚ) ^ 3)) := by
    intro m hm
    have h5 := (hb3_mod5 m hm).mono (by omega : 4 ≤ 5)
    rw [Finset.mem_Ico] at hm
    have hcm : Nat.Coprime m p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hH0 : PDiv p 0 (H m) := PDiv.sum hp _ _ fun j hj => by
      rw [Finset.mem_Ico] at hj
      exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega))
    have hrem : PDiv p 4 ((p : ℚ) ^ 3 * (3 * (p : ℚ) * H m) / ((m : ℚ) ^ 3)) := by
      have hrew : (p : ℚ) ^ 3 * (3 * (p : ℚ) * H m) / (m : ℚ) ^ 3 =
          (3 * (p : ℚ) ^ 4 * H m) / (((m ^ 3 : ℕ) : ℚ)) := by push_cast; ring
      rw [hrew]
      exact (((PDiv.intCast p 3).zero_mul (PDiv.pow_p p 4)).mul_zero hH0).div_nat_coprime
        (hcm.pow_left 3)
    have hrew : b (m * q) ^ 3 - (p : ℚ) ^ 3 / (m : ℚ) ^ 3 =
        (b (m * q) ^ 3 - (p : ℚ) ^ 3 * (1 + 3 * (p : ℚ) * H m) / (m : ℚ) ^ 3) +
        (p : ℚ) ^ 3 * (3 * (p : ℚ) * H m) / (m : ℚ) ^ 3 := by ring
    rw [hrew]
    exact h5.add hp hrem
  -- Step A: Replace (PProd p r (m*q))^3 - 1 by 3*(p^r * E1(m*q) - (1/2) * p^(2*r) * m * S2(r-1)) mod p^(3*r)
  have hP3_reduce : ∀ m ∈ Finset.Ico 1 p,
      PDiv p (3 * r) (((PProd p r (m * q)) ^ 3 - 1) -
        3 * ((p : ℚ) ^ r * E1 p (m * q) - (p : ℚ) ^ (2 * r) * (m : ℚ) * S2 p (r - 1) / 2)) := by
    intro m hm
    have hPsub : PDiv p (3 * r - 2) (PProd p r (m * q) - 1) :=
      (PProd_sub_one_bound (p := p) (r := r) (m := m) (v := r - 2) hp hp5 (by omega)).mono
        (by omega)
    have hquad := PProd_quad_expand (p := p) (r := r) (u := m * q) hp hp5
    have hE1 : PDiv p (2 * r - 2) (E1 p (m * q)) :=
      (E1_pdiv_bound (p := p) (m := m) (v := r - 2) hp hp5).mono (by omega)
    have hUSet : USet p (m * q) 1 = USet p m (r - 1) := by
      simp only [USet, q, pow_one, ← pow_succ, show r - 2 + 1 = r - 1 by omega, mul_assoc]
    have hE2_diff : PDiv p (3 * r)
        ((p : ℚ) ^ (2 * r) * ((E1 p (m * q)) ^ 2 -
          ∑ t ∈ USet p (m * q) 1, ((t : ℚ)⁻¹) ^ 2) / 2 +
          (p : ℚ) ^ (2 * r) * (m : ℚ) * S2 p (r - 1) / 2) := by
      have hrew : (p : ℚ) ^ (2 * r) * ((E1 p (m * q)) ^ 2 -
            ∑ t ∈ USet p (m * q) 1, ((t : ℚ)⁻¹) ^ 2) / 2 +
          (p : ℚ) ^ (2 * r) * (m : ℚ) * S2 p (r - 1) / 2 =
          ((p : ℚ) ^ (2 * r) * ((E1 p (m * q)) ^ 2 -
            ((∑ t ∈ USet p m (r - 1), ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p (r - 1)))) / 2 := by
        rw [hUSet]; ring
      rw [hrew]
      have hsq_b := (sum_USet_inv_sq_blocks (p := p) (m := m) (e := r - 1) hp hp5 (by omega)).mono
        (by omega : r ≤ 2 * (r - 1))
      have hE1_2 := (hE1.pow 2).mono (by omega : r ≤ 2 * (2 * r - 2))
      have hmul := (PDiv.pow_p p (2 * r)).mul (hE1_2.sub hp hsq_b)
      have hdiv := hmul.div_nat_coprime (coprime_two_of_ge_five hp hp5)
      simpa [Nat.cast_ofNat, show 2 * r + r = 3 * r by omega] using hdiv
    have hP1_red : PDiv p (3 * r) (PProd p r (m * q) - 1 -
        ((p : ℚ) ^ r * E1 p (m * q) - (p : ℚ) ^ (2 * r) * (m : ℚ) * S2 p (r - 1) / 2)) := by
      have hrew : PProd p r (m * q) - 1 -
          ((p : ℚ) ^ r * E1 p (m * q) - (p : ℚ) ^ (2 * r) * (m : ℚ) * S2 p (r - 1) / 2) =
          (PProd p r (m * q) - 1 - (p : ℚ) ^ r * E1 p (m * q) -
            (p : ℚ) ^ (2 * r) * ((E1 p (m * q)) ^ 2 -
              ∑ t ∈ USet p (m * q) 1, ((t : ℚ)⁻¹) ^ 2) / 2) +
          ((p : ℚ) ^ (2 * r) * ((E1 p (m * q)) ^ 2 -
              ∑ t ∈ USet p (m * q) 1, ((t : ℚ)⁻¹) ^ 2) / 2 +
            (p : ℚ) ^ (2 * r) * (m : ℚ) * S2 p (r - 1) / 2) := by ring
      rw [hrew]
      exact hquad.add hp hE2_diff
    have hrew3 : ((PProd p r (m * q)) ^ 3 - 1) -
        3 * ((p : ℚ) ^ r * E1 p (m * q) - (p : ℚ) ^ (2 * r) * (m : ℚ) * S2 p (r - 1) / 2) =
        3 * (PProd p r (m * q) - 1 -
          ((p : ℚ) ^ r * E1 p (m * q) - (p : ℚ) ^ (2 * r) * (m : ℚ) * S2 p (r - 1) / 2)) +
        (PProd p r (m * q) - 1) ^ 2 * (PProd p r (m * q) + 2) := by ring
    rw [hrew3]
    have hP0 : PDiv p 0 (PProd p r (m * q) + 2) := by
      have hp0 := (hPsub.mono (Nat.zero_le _)).add hp (PDiv.intCast p 1)
      exact (by simpa using hp0 : PDiv p 0 (PProd p r (m * q))).add hp (PDiv.intCast p 2)
    exact ((PDiv.intCast p 3).zero_mul hP1_red).add hp
      (((hPsub.pow 2).mono (by omega : 3 * r ≤ 2 * (3 * r - 2))).mul_zero hP0)
  -- Step B: The E2 contribution: ∑ m, b(m*q)^3 * (-3/2 * p^(2*r) * m * S2(r-1)) has PDiv p (3*r + 3)
  have hE2_tot : PDiv p (3 * r + 3) (∑ m ∈ Finset.Ico 1 p,
      b (m * q) ^ 3 * (-(3 : ℚ) * (p : ℚ) ^ (2 * r) * (m : ℚ) * S2 p (r - 1) / 2)) := by
    have hS2 : PDiv p (r - 1) (S2 p (r - 1)) := sum_USet_inv_sq hp hp5 (by omega)
    have hcoeff : PDiv p (3 * r - 1) (-(3 : ℚ) * (p : ℚ) ^ (2 * r) * S2 p (r - 1) / 2) := by
      have h1 : PDiv p (3 * r - 1) (-(3 : ℚ) * (p : ℚ) ^ (2 * r) * S2 p (r - 1)) := by
        have hm := ((PDiv.intCast p (-3)).zero_mul (PDiv.pow_p p (2 * r))).mul hS2
        rwa [show 2 * r + (r - 1) = 3 * r - 1 by omega] at hm
      simpa [Nat.cast_ofNat] using h1.div_nat_coprime (coprime_two_of_ge_five hp hp5)
    have hfact : (∑ m ∈ Finset.Ico 1 p,
        b (m * q) ^ 3 * (-(3 : ℚ) * (p : ℚ) ^ (2 * r) * (m : ℚ) * S2 p (r - 1) / 2)) =
        (-(3 : ℚ) * (p : ℚ) ^ (2 * r) * S2 p (r - 1) / 2) *
          ∑ m ∈ Finset.Ico 1 p, b (m * q) ^ 3 * (m : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hfact]
    have hsum_m : PDiv p 4 (∑ m ∈ Finset.Ico 1 p, b (m * q) ^ 3 * (m : ℚ)) := by
      have hlead : PDiv p 4 ((p : ℚ) ^ 3 * ∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 2) := by
        rw [← USet_one_eq_Ico hp]
        exact (PDiv.pow_p p 3).mul (sum_USet_inv_sq hp hp5 (le_refl 1))
      have hdiff : PDiv p 4 ((∑ m ∈ Finset.Ico 1 p, b (m * q) ^ 3 * (m : ℚ)) -
          (p : ℚ) ^ 3 * ∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply PDiv.sum hp
        intro m hm
        have hmm := Finset.mem_Ico.mp hm
        have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrew : b (m * q) ^ 3 * (m : ℚ) - (p : ℚ) ^ 3 * ((m : ℚ)⁻¹) ^ 2 =
            (b (m * q) ^ 3 - (p : ℚ) ^ 3 / (m : ℚ) ^ 3) * (m : ℚ) := by
          rw [inv_pow]; field_simp [hm0]
        rw [hrew]
        exact (hb3_mod4 m hm).mul_zero (PDiv.natCast p m)
      simpa using hdiff.add hp hlead
    have hm := hcoeff.mul hsum_m
    rwa [show 3 * r - 1 + 4 = 3 * r + 3 by omega] at hm
  -- Step C: Helper for C * ∑ m, b(m*q)^3 * m^2 when PDiv p (3*r - 2) C
  have hC_m2 : ∀ C : ℚ, PDiv p (3 * r - 2) C →
      PDiv p (3 * r + 3) (C * ∑ m ∈ Finset.Ico 1 p, b (m * q) ^ 3 * (m : ℚ) ^ 2) := by
    intro C hC
    have hsum5 : PDiv p 5 (∑ m ∈ Finset.Ico 1 p, b (m * q) ^ 3 * (m : ℚ) ^ 2) := by
      have hlead : PDiv p 5 ((p : ℚ) ^ 3 * (∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹) +
          3 * (p : ℚ) ^ 4 * (∑ m ∈ Finset.Ico 1 p, H m / (m : ℚ))) := by
        have h1 := (PDiv.pow_p p 3).mul (wolstenholme_H1 hp hp5)
        have h2 := ((PDiv.intCast p 3).zero_mul (PDiv.pow_p p 4)).mul (sum_H_div_self hp hp5)
        exact h1.add hp h2
      have hdiff : PDiv p 5 ((∑ m ∈ Finset.Ico 1 p, b (m * q) ^ 3 * (m : ℚ) ^ 2) -
          ((p : ℚ) ^ 3 * (∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹) +
            3 * (p : ℚ) ^ 4 * (∑ m ∈ Finset.Ico 1 p, H m / (m : ℚ)))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply PDiv.sum hp
        intro m hm
        have hmm := Finset.mem_Ico.mp hm
        have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrew : b (m * q) ^ 3 * (m : ℚ) ^ 2 -
            ((p : ℚ) ^ 3 * (m : ℚ)⁻¹ + 3 * (p : ℚ) ^ 4 * (H m / (m : ℚ))) =
            (b (m * q) ^ 3 - (p : ℚ) ^ 3 * (1 + 3 * (p : ℚ) * H m) / (m : ℚ) ^ 3) *
              (m : ℚ) ^ 2 := by
          field_simp [hm0]
        rw [hrew]
        exact (hb3_mod5 m hm).mul_zero (PDiv.of_int_eq ((m : ℤ) ^ 2) (by push_cast; ring))
      simpa using hdiff.add hp hlead
    have hm := hC.mul hsum5
    rwa [show 3 * r - 2 + 5 = 3 * r + 3 by omega] at hm
  -- Step D: The E1 contribution: ∑ m, b(m*q)^3 * (3 * p^r * E1(m*q)) has PDiv p (3*r + 3)
  have hE1_tot : PDiv p (3 * r + 3)
      (∑ m ∈ Finset.Ico 1 p, b (m * q) ^ 3 * (3 * (p : ℚ) ^ r * E1 p (m * q))) := by
    apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
    rw [Nat.cast_ofNat, Finset.mul_sum]
    by_cases hr3 : 3 ≤ r
    · -- Case r >= 3: use E1_cong_general (3*(r-1) >= 2*r)
      set C : ℚ := -(3 : ℚ) * (p : ℚ) ^ (2 * r - 1) * S2 p (r - 1)
      have hC : PDiv p (3 * r - 2) C := by
        have hS2 := sum_USet_inv_sq (p := p) (e := r - 1) hp hp5 (by omega)
        have hm := ((PDiv.intCast p (-3)).zero_mul (PDiv.pow_p p (2 * r - 1))).mul hS2
        rwa [show 2 * r - 1 + (r - 1) = 3 * r - 2 by omega] at hm
      have hmain := hC_m2 C hC
      have hdiff : PDiv p (3 * r + 3)
          ((∑ m ∈ Finset.Ico 1 p, 2 * (b (m * q) ^ 3 * (3 * (p : ℚ) ^ r * E1 p (m * q)))) -
            C * ∑ m ∈ Finset.Ico 1 p, b (m * q) ^ 3 * (m : ℚ) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply PDiv.sum hp
        intro m hm
        have hE1g := (E1_cong_general (p := p) (m := m) (v := r - 2) hp hp5).mono
          (by omega : 2 * r ≤ 3 * (r - 2 + 1))
        have hrew : 2 * (b (m * q) ^ 3 * (3 * (p : ℚ) ^ r * E1 p (m * q))) -
            C * (b (m * q) ^ 3 * (m : ℚ) ^ 2) =
            b (m * q) ^ 3 * (3 * (p : ℚ) ^ r *
              (2 * E1 p (m * q) + (m : ℚ) ^ 2 * (p : ℚ) ^ (r - 2 + 1) * S2 p (r - 2 + 1))) := by
          simp only [C, q]
          rw [show r - 2 + 1 = r - 1 by omega,
              show (p : ℚ) ^ (2 * r - 1) = (p : ℚ) ^ r * (p : ℚ) ^ (r - 1) by
                rw [← pow_add, show r + (r - 1) = 2 * r - 1 by omega]]
          ring
        rw [hrew]
        have hb3 := (hb_pdiv1 m hm).pow 3
        have h3r : PDiv p r (3 * (p : ℚ) ^ r) := (PDiv.intCast p 3).zero_mul (PDiv.pow_p p r)
        have hm2 := hb3.mul (h3r.mul hE1g)
        rwa [show 3 * 1 + (r + 2 * r) = 3 * r + 3 by omega] at hm2
      simpa using hdiff.add hp hmain
    · -- Case r = 2: use E1_cong_v0
      have hr2 : r = 2 := by omega
      subst hr2
      have hq1 : q = 1 := by simp [q]
      simp only [hq1, mul_one]
      let A1 : ℚ := ∑ j ∈ Finset.Ico 1 p, (((j * (p - j) : ℕ) : ℚ))⁻¹
      let A2 : ℚ := ∑ j ∈ Finset.Ico 1 p, ((((j * (p - j) : ℕ) : ℚ)) ^ 2)⁻¹
      set C : ℚ := 3 * (p : ℚ) ^ 3 * A1
      have hC : PDiv p 4 C := by
        have hm := ((PDiv.intCast p 3).zero_mul (PDiv.pow_p p 3)).mul (A1_pdiv_one hp hp5)
        exact hm
      have hmain1 := hC_m2 C (by simpa using hC)
      -- Second part: -3 * p^5 * A2 * ∑ m, b(m)^3 * (m^2 * (m^2 - 1) / 2) has PDiv p 9
      have hA2_0 : PDiv p 0 A2 := by
        apply PDiv.sum hp
        intro j hj; rw [Finset.mem_Ico] at hj
        have hcj : Nat.Coprime j p := coprime_of_not_dvd hp (fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega)
        have hcpj : Nat.Coprime (p - j) p := coprime_of_not_dvd hp (fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega)
        have h1 := PDiv.inv_nat_coprime ((hcj.mul_left hcpj).pow_left 2)
        simpa [Nat.cast_pow] using h1
      have hmain2 : PDiv p 9 (-(3 : ℚ) * (p : ℚ) ^ 5 * A2 *
          ∑ m ∈ Finset.Ico 1 p, b m ^ 3 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2)) := by
        have hcoeff : PDiv p 5 (-(3 : ℚ) * (p : ℚ) ^ 5 * A2) :=
          ((PDiv.intCast p (-3)).zero_mul (PDiv.pow_p p 5)).mul_zero hA2_0
        have hsum4 : PDiv p 4 (∑ m ∈ Finset.Ico 1 p,
            b m ^ 3 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2)) := by
          have hlead : PDiv p 4 ((p : ℚ) ^ 3 *
              ((∑ m ∈ Finset.Ico 1 p, (m : ℚ)) - (∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹)) / 2) := by
            have hsum_m : PDiv p 1 (∑ m ∈ Finset.Ico 1 p, (m : ℚ)) := by
              have hval : (∑ m ∈ Finset.Ico 1 p, (m : ℚ)) = (p : ℚ) * ((p : ℚ) - 1) / 2 := by
                have hnat : 2 * (∑ m ∈ Finset.Ico 1 p, m) = p * (p - 1) := by
                  have h1 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
                    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
                    have := hp.pos; omega
                  have h2 : ∑ m ∈ Finset.range p, m = ∑ m ∈ Finset.Ico 1 p, m := by
                    rw [h1, Finset.sum_insert (by simp), zero_add]
                  rw [← h2, mul_comm, Finset.sum_range_id_mul_two]
                have hq : 2 * (∑ m ∈ Finset.Ico 1 p, (m : ℚ)) = (p : ℚ) * ((p - 1 : ℕ) : ℚ) := by
                  have hcast := congrArg (fun n : ℕ => (n : ℚ)) hnat
                  simpa [Nat.cast_mul, Nat.cast_sum] using hcast
                have hsub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
                  exact_mod_cast Nat.cast_sub hp.one_le
                rw [hsub] at hq
                linarith
              rw [hval]
              have hnum : PDiv p 1 ((p : ℚ) * ((p : ℚ) - 1)) :=
                (PDiv.p p).mul_zero (PDiv.of_int_eq ((p : ℤ) - 1) (by push_cast; ring))
              simpa [Nat.cast_ofNat] using hnum.div_nat_coprime (coprime_two_of_ge_five hp hp5)
            have hdiff1 := hsum_m.sub hp ((wolstenholme_H1 hp hp5).mono (by omega))
            have hm := ((PDiv.pow_p p 3).mul hdiff1).div_nat_coprime (coprime_two_of_ge_five hp hp5)
            simpa [Nat.cast_ofNat] using hm
          have hdiff : PDiv p 4 ((∑ m ∈ Finset.Ico 1 p,
              b m ^ 3 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2)) -
              (p : ℚ) ^ 3 * ((∑ m ∈ Finset.Ico 1 p, (m : ℚ)) -
                (∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹)) / 2) := by
            have hrew_lead : (p : ℚ) ^ 3 * ((∑ m ∈ Finset.Ico 1 p, (m : ℚ)) -
                  (∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹)) / 2 =
                ∑ m ∈ Finset.Ico 1 p, ((p : ℚ) ^ 3 * ((m : ℚ) - (m : ℚ)⁻¹) / 2) := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
            rw [hrew_lead, ← Finset.sum_sub_distrib]
            apply PDiv.sum hp
            intro m hm
            have hmm := Finset.mem_Ico.mp hm
            have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hrew : b m ^ 3 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2) -
                (p : ℚ) ^ 3 * ((m : ℚ) - (m : ℚ)⁻¹) / 2 =
                ((b m ^ 3 - (p : ℚ) ^ 3 / (m : ℚ) ^ 3) * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1))) / 2 := by
              field_simp [hm0]
            rw [hrew]
            have h4 : PDiv p 4 (b m ^ 3 - (p : ℚ) ^ 3 / (m : ℚ) ^ 3) := by
              simpa [q] using hb3_mod4 m hm
            have hpoly : PDiv p 0 ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1)) :=
              PDiv.of_int_eq ((m : ℤ) ^ 2 * ((m : ℤ) ^ 2 - 1)) (by push_cast; ring)
            simpa [Nat.cast_ofNat] using (h4.mul_zero hpoly).div_nat_coprime
              (coprime_two_of_ge_five hp hp5)
          simpa using hdiff.add hp hlead
        exact hcoeff.mul hsum4
      have hmain1' : PDiv p 9 (C * ∑ m ∈ Finset.Ico 1 p, b m ^ 3 * (m : ℚ) ^ 2) := by
        simpa [hq1] using hmain1
      have hdiff : PDiv p 9
          ((∑ m ∈ Finset.Ico 1 p, 2 * (b m ^ 3 * (3 * (p : ℚ) ^ 2 * E1 p m))) -
            (C * (∑ m ∈ Finset.Ico 1 p, b m ^ 3 * (m : ℚ) ^ 2) +
              (-(3 : ℚ) * (p : ℚ) ^ 5 * A2 *
                ∑ m ∈ Finset.Ico 1 p, b m ^ 3 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2)))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply PDiv.sum hp
        intro m hm
        have hE1v0 := E1_cong_v0 (p := p) (m := m) hp hp5
        have hrew : 2 * (b m ^ 3 * (3 * (p : ℚ) ^ 2 * E1 p m)) -
            (C * (b m ^ 3 * (m : ℚ) ^ 2) +
              -(3 : ℚ) * (p : ℚ) ^ 5 * A2 *
                (b m ^ 3 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2))) =
            b m ^ 3 * (3 * (p : ℚ) ^ 2 *
              (2 * E1 p m - (p : ℚ) * A1 * (m : ℚ) ^ 2 +
                (p : ℚ) ^ 3 * A2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2))) := by
          simp only [C]; ring
        rw [hrew]
        have hb3 : PDiv p 3 (b m ^ 3) := by
          have := (hb_pdiv1 m hm).pow 3
          simpa [q] using this
        have h3p2 : PDiv p 2 (3 * (p : ℚ) ^ 2) :=
          (PDiv.intCast p 3).zero_mul (PDiv.pow_p p 2)
        exact (hb3.mul (h3p2.mul hE1v0)).mono (by omega)
      have htot := hdiff.add hp (hmain1'.add hp hmain2)
      simpa using htot
  -- Step E: Combine Steps A, B, D
  have hdiff_all : PDiv p (3 * r + 3)
      ((∑ m ∈ Finset.Ico 1 p, b (m * q) ^ 3 * ((PProd p r (m * q)) ^ 3 - 1)) -
        ((∑ m ∈ Finset.Ico 1 p, b (m * q) ^ 3 * (3 * (p : ℚ) ^ r * E1 p (m * q))) +
          (∑ m ∈ Finset.Ico 1 p,
            b (m * q) ^ 3 * (-(3 : ℚ) * (p : ℚ) ^ (2 * r) * (m : ℚ) * S2 p (r - 1) / 2)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro m hm
    have hrew : b (m * q) ^ 3 * ((PProd p r (m * q)) ^ 3 - 1) -
        (b (m * q) ^ 3 * (3 * (p : ℚ) ^ r * E1 p (m * q)) +
          b (m * q) ^ 3 * (-(3 : ℚ) * (p : ℚ) ^ (2 * r) * (m : ℚ) * S2 p (r - 1) / 2)) =
        b (m * q) ^ 3 * (((PProd p r (m * q)) ^ 3 - 1) -
          3 * ((p : ℚ) ^ r * E1 p (m * q) - (p : ℚ) ^ (2 * r) * (m : ℚ) * S2 p (r - 1) / 2)) := by
      ring
    rw [hrew]
    have hm1 := ((hb_pdiv1 m hm).pow 3).mul (hP3_reduce m hm)
    rwa [show 3 * 1 + 3 * r = 3 * r + 3 by omega] at hm1
  simpa using hdiff_all.add hp (hE1_tot.add hp hE2_tot)

private lemma S_div_pdiv {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    PDiv p (3 * r + 3)
      (∑ u ∈ Finset.Ico 1 (p ^ (r - 1)),
        (((p ^ (r - 1) + u - 1).choose u : ℕ) : ℚ) ^ 3 * ((PProd p r u) ^ 3 - 1)) := by
  set M := p ^ (r - 1)
  let S := Finset.Ico 1 M
  let F1 := S.filter (fun u => padicValNat p u + 4 ≤ r)
  let F2 := S.filter (fun u => padicValNat p u + 3 = r)
  let F3 := S.filter (fun u => padicValNat p u + 2 = r)
  have hpart : S = F1 ∪ F2 ∪ F3 := by
    ext u
    simp only [S, F1, F2, F3, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · intro hu
      have hv := padicValNat_lt_of_lt_pow hp hu.1 hu.2
      omega
    · rintro ((h | h) | h) <;> exact h.1
  have hdisj12 : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [F1, F2, Finset.mem_filter] at h1 h2; omega
  have hdisj123 : Disjoint (F1 ∪ F2) F3 := by
    rw [Finset.disjoint_left]; intro u h12 h3
    simp only [F1, F2, F3, Finset.mem_union, Finset.mem_filter] at h12 h3
    rcases h12 with h1 | h2 <;> omega
  rw [show Finset.Ico 1 M = F1 ∪ F2 ∪ F3 from hpart,
      Finset.sum_union hdisj123, Finset.sum_union hdisj12]
  exact ((S_div_v_le hp hp5 hr).add hp (S_div_v_sub3 hp hp5 hr)).add hp (S_div_v_sub2 hp hp5 hr)

-- ============================================================
-- Step 9: Part 2 and main theorem
-- ============================================================

private lemma part2 (p r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    (p : ℤ) ^ (3 * r + 3) ∣ OMA.S_oeis_a375178.a (p ^ r) - OMA.S_oeis_a375178.a (p ^ (r - 1)) := by
  apply PDiv.int_dvd_of_pdiv hp
  set N := p ^ r
  set M := p ^ (r - 1)
  have hNM : N = p * M := by
    simp only [N, M]; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
  have hsplit : ((OMA.S_oeis_a375178.a N - OMA.S_oeis_a375178.a M : ℤ) : ℚ) =
      (∑ u ∈ Finset.Ico 1 M, (((M + u - 1).choose u : ℕ) : ℚ) ^ 3 * ((PProd p r u) ^ 3 - 1)) +
      (∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
        (((N + p * u + j - 1).choose (p * u + j) : ℕ) : ℚ) ^ 3) := by
    simp only [OMA.S_oeis_a375178.a]
    push_cast
    have hrange_split : (∑ k ∈ Finset.range N, (((N + k - 1).choose k : ℕ) : ℚ) ^ 3) =
        (∑ u ∈ Finset.range M, (((N + p * u - 1).choose (p * u) : ℕ) : ℚ) ^ 3) +
        (∑ u ∈ Finset.range M, ∑ j ∈ Finset.Ico 1 p,
          (((N + p * u + j - 1).choose (p * u + j) : ℕ) : ℚ) ^ 3) := by
      have h1 : (∑ k ∈ Finset.range N, (((N + k - 1).choose k : ℕ) : ℚ) ^ 3) =
          ∑ u ∈ Finset.range M, ∑ j ∈ Finset.range p,
            (((N + (p * u + j) - 1).choose (p * u + j) : ℕ) : ℚ) ^ 3 := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun k _ => (k / p, k % p)) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range, hNM] at hk
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨Nat.div_lt_of_lt_mul hk, Nat.mod_lt k hp.pos⟩
        · intro a _ b _ hab
          have h1 : a / p = b / p := congrArg Prod.fst hab
          have h2 : a % p = b % p := congrArg Prod.snd hab
          rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
        · intro ⟨u, j⟩ huj
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at huj
          refine ⟨p * u + j, ?_, ?_⟩
          · rw [Finset.mem_range, hNM]
            calc p * u + j < p * u + p := by omega
              _ = p * (u + 1) := by ring
              _ ≤ p * M := Nat.mul_le_mul_left p (by omega)
          · ext <;> dsimp
            · rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt huj.2, add_zero]
            · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt huj.2]
        · intro k _; dsimp; rw [Nat.div_add_mod]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hrp : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; have := hp.pos; omega
      rw [hrp, Finset.sum_insert (by simp)]
      simp only [add_zero, add_assoc]
    rw [hrange_split]
    have hdiv_eq : (∑ u ∈ Finset.range M, (((N + p * u - 1).choose (p * u) : ℕ) : ℚ) ^ 3) -
        (∑ u ∈ Finset.range M, (((M + u - 1).choose u : ℕ) : ℚ) ^ 3) =
        ∑ u ∈ Finset.Ico 1 M, (((M + u - 1).choose u : ℕ) : ℚ) ^ 3 * ((PProd p r u) ^ 3 - 1) := by
      have hM1 : 1 ≤ M := Nat.one_le_pow _ _ hp.pos
      have hrM : Finset.range M = insert 0 (Finset.Ico 1 M) := by
        ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [← Finset.sum_sub_distrib, hrM, Finset.sum_insert (by simp)]
      simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, one_pow, sub_self, zero_add]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [choose_div_eq_PProd p r u hp (by omega), mul_pow]
      ring
    linarith
  rw [hsplit]
  exact (S_div_pdiv hp hp5 hr).add hp (S_ndiv_pdiv hp hp5 hr)

end OMA_A375178

theorem oma_root_main_oeis_a375178 : type_of% @OMA.S_oeis_a375178.main :=
  ⟨OMA_A375178.part1, OMA_A375178.part2⟩

theorem OMA.solution : OMA.R_oeis_a375178_R1.H2 :=
  oma_root_main_oeis_a375178.2
