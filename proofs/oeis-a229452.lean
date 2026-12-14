import OMAStatements.S_oeis_a229452
import Mathlib

/-!
# Proof of OEIS A229452 (integrality and supercongruences mod p^(3k) for all m >= 1 and (r, s))

-- Credit: Daniel Whorlow (@draonbioetl)

We prove all three parts of Peter Bala's conjecture for OEIS A229452:
for every `m >= 1` and `A : PowerSeries ℚ` with `constantCoeff A = 1` and
`X * derivative ℚ A = A * ∑_{k >= 1} c(m, k) * X ^ k` where `c(m, k) = (m*k)! / (m! * k!^m)`:
1. `bb A 1 1 n` is an integer for every `n >= 1` (in fact `A` and `zpowS A e` have integer coefficients).
2. For all primes `p >= 5` and `n, k >= 1`, `bb A 1 1 (n * p^k) - bb A 1 1 (n * p^(k-1)) = p^(3k) * z`.
3. For `m = 3` (in fact all `m >= 2`), all `r >= 1`, `s : ℤ`, primes `p >= 5`, `n, k >= 1`,
   `bb A r s (n * p^k) - bb A r s (n * p^(k-1)) = p^(3k) * z`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset PowerSeries ArithmeticFunction

namespace OMA_A229452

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

private lemma PDiv.of_int_eq {p : ℕ} {q : ℚ} (a : ℤ) (h : q = (a : ℚ)) : PDiv p 0 q :=
  h ▸ PDiv.intCast p a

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

private lemma PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : Nat.Coprime d p) :
    PDiv p k (q / (d : ℚ)) := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  push_cast; ring

private lemma PDiv.of_mul_nat_coprime {p k d : ℕ} {q : ℚ} (hd0 : d ≠ 0)
    (hd : Nat.Coprime d p) (h : PDiv p k ((d : ℚ) * q)) : PDiv p k q := by
  have hdiv := h.div_nat_coprime hd
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have heq : (d : ℚ) * q / (d : ℚ) = q := by field_simp [hdq]
  rwa [heq] at hdiv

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

private lemma PDiv.mul_sub_one {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k (q₁ - 1)) (h₂ : PDiv p k (q₂ - 1)) :
    PDiv p k (q₁ * q₂ - 1) := by
  have hq10 : PDiv p 0 q₁ := by
    have := (h₁.mono (Nat.zero_le k)).add hp (PDiv.intCast p 1)
    simpa using this
  have hrew : q₁ * q₂ - 1 = q₁ * (q₂ - 1) + (q₁ - 1) := by ring
  rw [hrew]
  exact (hq10.zero_mul h₂).add hp h₁

private lemma PDiv.finset_prod_sub_one {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i - 1)) :
    PDiv p k ((∏ i ∈ s, f i) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact PDiv.mul_sub_one hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma prod_one_add_sub_one {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) :=
  PDiv.finset_prod_sub_one hp s _ fun i hi => by simpa using hf i hi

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


-- ============================================================
-- Step 7: Product identities for binomial coefficients
-- ============================================================

private lemma choose_add_eq_prod (n u : ℕ) :
    (((n + u).choose u : ℕ) : ℚ) = ∏ i ∈ Finset.Icc 1 u, ((n + i : ℚ) / (i : ℚ)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    rw [← ih]
    have hrec : (n + (u + 1)).choose (u + 1) * (u + 1) = (n + u).choose u * (n + u + 1) := by
      have h1 := Nat.add_one_mul_choose_eq (n + u) u
      have h2 : (n + u).choose u * (n + u + 1) = (n + u + 1) * (n + u).choose u := mul_comm _ _
      have h3 : (n + (u + 1)).choose (u + 1) * (u + 1) = (u + 1) * (n + u + 1).choose (u + 1) := by
        rw [mul_comm, Nat.add_assoc]
      linarith
    have hu1 : ((u + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hrecQ : (((n + (u + 1)).choose (u + 1) : ℕ) : ℚ) * ((u + 1 : ℕ) : ℚ) =
        (((n + u).choose u : ℕ) : ℚ) * ((n + u + 1 : ℕ) : ℚ) := by
      exact_mod_cast hrec
    field_simp [hu1]
    push_cast at hrecQ ⊢
    linarith

private lemma Icc_split_dvd_prod {R : Type*} [CommMonoid R] (p u : ℕ) (hp : p.Prime)
    (f : ℕ → R) :
    ∏ i ∈ Finset.Icc 1 u, f i =
      (∏ t ∈ Finset.Icc 1 (u / p), f (p * t)) *
        (∏ i ∈ (Finset.Icc 1 u).filter (fun i => ¬ p ∣ i), f i) := by
  have hpart := (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 u) (fun i => p ∣ i) f).symm
  rw [hpart]
  congr 1
  refine Finset.prod_bij (fun i _ => i / p) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    rcases hi.2 with ⟨k, rfl⟩
    have hk : 1 ≤ k := by nlinarith [hp.pos]
    have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp.pos
    rw [hdiv]
    exact ⟨hk, (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter] at ha hb
    have h1 := Nat.mul_div_cancel' ha.2
    have h2 := Nat.mul_div_cancel' hb.2
    linarith [congrArg (p * ·) hab]
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    have hle : p * t ≤ u := by
      have := (Nat.le_div_iff_mul_le hp.pos).mp ht.2
      linarith
    refine ⟨p * t, ?_, Nat.mul_div_cancel_left t hp.pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith [hp.two_le], hle⟩, ⟨t, rfl⟩⟩
  · intro i hi
    simp only [Finset.mem_filter] at hi
    rw [Nat.mul_div_cancel' hi.2]

private lemma filter_Icc_p_mul_eq_USet (p b : ℕ) (_hp : p.Prime) :
    (Finset.Icc 1 (p * b)).filter (fun i => ¬ p ∣ i) = USet p b 1 := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc, mem_USet, pow_one]
  have hpb : b * p = p * b := mul_comm b p
  constructor
  · rintro ⟨⟨_, hle⟩, hnd⟩
    refine ⟨?_, hnd⟩
    have hne : t ≠ p * b := fun h => hnd (h ▸ dvd_mul_right p b)
    omega
  · rintro ⟨hlt, hnd⟩
    have ht1 : 1 ≤ t := by
      by_contra h0
      have : t = 0 := by omega
      exact hnd (this ▸ dvd_zero p)
    exact ⟨⟨ht1, by linarith⟩, hnd⟩

private lemma choose_p_mul_eq_choose_mul_prod (p a b : ℕ) (hp : p.Prime) (hba : b ≤ a) :
    (((p * a).choose (p * b) : ℕ) : ℚ) =
      ((a.choose b : ℕ) : ℚ) *
        ∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) := by
  set d := a - b
  have ha : d + b = a := Nat.sub_add_cancel hba
  have hpa : p * d + p * b = p * a := by rw [← mul_add, ha]
  rw [← hpa, ← ha, choose_add_eq_prod, choose_add_eq_prod]
  rw [Icc_split_dvd_prod p (p * b) hp]
  rw [Nat.mul_div_cancel_left b hp.pos, filter_Icc_p_mul_eq_USet p b hp]
  congr 1
  · refine Finset.prod_congr rfl fun t ht => ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
    push_cast
    field_simp [hp0, ht0]
  · refine Finset.prod_congr rfl fun t ht => ?_
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    push_cast
    field_simp [ht0]
    ring

private lemma card_USet_one_even (p b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Even (USet p b 1).card := by
  have hcard : (USet p b 1).card = b * (p - 1) := by
    have hsum : (USet p b 1).card = ∑ _t ∈ USet p b 1, (1 : ℕ) := by simp
    rw [hsum, sum_USet_split_blocks p b 1 le_rfl]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range]
    rw [USet_one_eq_Ico hp, Nat.card_Ico]
  rw [hcard]
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hp_odd with ⟨k, rfl⟩
  rw [Nat.add_sub_cancel]
  exact ⟨b * k, by ring⟩

private lemma prod_USet_pos_eq_neg (p a b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hba : b ≤ a) :
    (∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ))) =
      ∏ s ∈ USet p b 1, (1 + ((-(p * a : ℤ) : ℚ)) / (s : ℚ)) := by
  have hpb_eq : b * p = p * b := mul_comm b p
  have h1 : ∀ t ∈ USet p b 1,
      (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) =
        (((p * a : ℚ) - ((p * b - t : ℕ) : ℚ)) / (t : ℚ)) := by
    intro t ht
    have htm := mem_USet.mp ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hle_tb : t ≤ p * b := by rw [pow_one] at htm; linarith
    have hcast1 : ((p * (a - b) : ℕ) : ℚ) = (p : ℚ) * ((a : ℚ) - (b : ℚ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hba]
    have hcast2 : ((p * b - t : ℕ) : ℚ) = (p : ℚ) * (b : ℚ) - (t : ℚ) := by
      rw [Nat.cast_sub hle_tb, Nat.cast_mul]
    rw [hcast1, hcast2]
    field_simp [ht0]
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib]
  have hnum : (∏ t ∈ USet p b 1, ((p * a : ℚ) - ((p * b - t : ℕ) : ℚ))) =
      ∏ s ∈ USet p b 1, ((p * a : ℚ) - (s : ℚ)) := by
    refine Finset.prod_bij (fun t _ => p * b - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      rw [pow_one, hpb_eq] at ht ⊢
      have ht1 := pos_of_mem_USet (mem_USet.mpr (by rw [pow_one, hpb_eq]; exact ht))
      have hpb : p ∣ p * b := dvd_mul_right p b
      refine ⟨by omega, fun hsub => ht.2 ?_⟩
      have hadd : p * b - t + t = p * b := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpb)
    · intro x hx y hy hxy
      rw [mem_USet, pow_one, hpb_eq] at hx hy; omega
    · intro s hs
      rw [mem_USet, pow_one, hpb_eq] at hs
      have hs1 := pos_of_mem_USet (mem_USet.mpr (by rw [pow_one, hpb_eq]; exact hs))
      have hpb : p ∣ p * b := dvd_mul_right p b
      refine ⟨p * b - s, mem_USet.mpr ⟨by rw [pow_one, hpb_eq]; omega, fun hsub => hs.2 ?_⟩, by omega⟩
      have hadd : p * b - s + s = p * b := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpb)
    · intro _ _; rfl
  rw [hnum, ← Finset.prod_div_distrib]
  have h2 : ∀ s ∈ USet p b 1,
      ((p * a : ℚ) - (s : ℚ)) / (s : ℚ) = (-1 : ℚ) * (1 + ((-(p * a : ℤ) : ℚ)) / (s : ℚ)) := by
    intro s hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    push_cast
    field_simp [hs0]
    ring
  rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const]
  have hev := card_USet_one_even p b hp hp5
  rw [hev.neg_one_pow, one_mul]

-- ============================================================
-- Step 8: Kazandzidis's congruence via PDiv
-- ============================================================

private lemma prod_one_add_c_div_pdiv {p b x y : ℕ} {c : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hxy : x ≤ y)
    (hbx : p ^ x ∣ b) (hcy : (p : ℤ) ^ (y + 1) ∣ c) :
    PDiv p (2 * x + y + 3)
      ((∏ t ∈ USet p b 1, (1 + (c : ℚ) / (t : ℚ))) - 1) := by
  rcases hbx with ⟨m, rfl⟩
  have hbm : p ^ x * m = m * p ^ x := mul_comm _ _
  rw [hbm]
  have hUSet : USet p (m * p ^ x) 1 = USet p m (x + 1) := by
    simp only [USet, pow_succ, pow_zero, one_mul, mul_assoc]
  have hf : ∀ t ∈ USet p (m * p ^ x) 1, PDiv p (y + 1) ((c : ℚ) / (t : ℚ)) := by
    intro t ht
    have htm := mem_USet.mp ht
    exact (PDiv.intCast_pow_dvd hcy).div_nat_coprime (coprime_of_not_dvd hp htm.2)
  have hquad := prod_one_add_sub_quad hp (by omega) (USet p (m * p ^ x) 1)
    (fun t => (c : ℚ) / (t : ℚ)) hf
  have hrem : PDiv p (2 * x + y + 3)
      ((∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 -
        (∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ)) -
        ((∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ)) ^ 2 -
          ∑ t ∈ USet p (m * p ^ x) 1, ((c : ℚ) / (t : ℚ)) ^ 2) / 2) :=
    hquad.mono (by omega)
  have hsum1 : ∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ) = (c : ℚ) * E1 p (m * p ^ x) := by
    simp only [E1, div_eq_mul_inv, ← Finset.mul_sum]
  have hsum2 : ∑ t ∈ USet p (m * p ^ x) 1, ((c : ℚ) / (t : ℚ)) ^ 2 =
      (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2 := by
    rw [hUSet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hE1 : PDiv p (2 * x + 2) (E1 p (m * p ^ x)) := E1_pdiv_bound hp hp5
  have hc : PDiv p (y + 1) (c : ℚ) := PDiv.intCast_pow_dvd hcy
  have hlin : PDiv p (2 * x + y + 3) ((c : ℚ) * E1 p (m * p ^ x)) := by
    have hm := hc.mul hE1
    rwa [show y + 1 + (2 * x + 2) = 2 * x + y + 3 by omega] at hm
  have hE2 : PDiv p (x + 1) (∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) := by
    have hblk := (sum_USet_inv_sq_blocks (p := p) (m := m) (e := x + 1) hp hp5 (by omega)).mono
      (by omega : x + 1 ≤ 2 * (x + 1))
    have hS2 : PDiv p (x + 1) ((m : ℚ) * S2 p (x + 1)) :=
      (PDiv.natCast p m).zero_mul (sum_USet_inv_sq hp hp5 (by omega))
    simpa using hblk.add hp hS2
  have hq1 : PDiv p (2 * x + y + 3) (((c : ℚ) * E1 p (m * p ^ x)) ^ 2) := by
    have hp2 := hlin.pow 2
    exact hp2.mono (by omega)
  have hq2 : PDiv p (2 * x + y + 3)
      ((c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) := by
    have hc2 := hc.pow 2
    have hm := hc2.mul hE2
    exact hm.mono (by omega)
  have hq_div : PDiv p (2 * x + y + 3)
      ((((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
        (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2) := by
    simpa using (hq1.sub hp hq2).div_nat_coprime (d := 2) (coprime_two_of_ge_five hp hp5)
  rw [hsum1, hsum2] at hrem
  have hdecomp : (∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 =
      ((∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 -
        (c : ℚ) * E1 p (m * p ^ x) -
        (((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
          (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2) +
      (c : ℚ) * E1 p (m * p ^ x) +
      (((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
        (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2 := by ring
  rw [hdecomp]
  exact (hrem.add hp hlin).add hp hq_div

private lemma kazandzidis_choose_pdiv {p a b x y : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hba : b ≤ a) (hxy : x ≤ y)
    (hax : p ^ x ∣ a) (hbx : p ^ x ∣ b)
    (hy : p ^ y ∣ a ∨ p ^ y ∣ b ∨ p ^ y ∣ (a - b)) :
    PDiv p (2 * x + y + 3)
      ((((p * a).choose (p * b) : ℕ) : ℚ) / ((a.choose b : ℕ) : ℚ) - 1) := by
  have hpos : 0 < a.choose b := Nat.choose_pos hba
  have hne : ((a.choose b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hratio : (((p * a).choose (p * b) : ℕ) : ℚ) / ((a.choose b : ℕ) : ℚ) =
      ∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) := by
    rw [choose_p_mul_eq_choose_mul_prod p a b hp hba]
    exact mul_div_cancel_left₀ _ hne
  rcases hy with hya | hyb | hyd
  · rw [hratio, prod_USet_pos_eq_neg p a b hp hp5 hba]
    have hcy : (p : ℤ) ^ (y + 1) ∣ -(p * a : ℤ) := by
      rcases hya with ⟨k, rfl⟩
      refine ⟨-(k : ℤ), ?_⟩
      push_cast
      ring
    exact prod_one_add_c_div_pdiv hp hp5 hxy hbx hcy
  · have hsym1 : (p * a).choose (p * b) = (p * a).choose (p * (a - b)) := by
      rw [← Nat.choose_symm (Nat.mul_le_mul_left p hba)]
      congr 1; exact (Nat.mul_sub_left_distrib p a b).symm
    have hsym2 : a.choose b = a.choose (a - b) := (Nat.choose_symm hba).symm
    rw [hsym1, hsym2]
    have hne' : ((a.choose (a - b) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le a b)).ne'
    have hratio' : (((p * a).choose (p * (a - b)) : ℕ) : ℚ) / ((a.choose (a - b) : ℕ) : ℚ) =
        ∏ t ∈ USet p (a - b) 1, (1 + ((p * (a - (a - b)) : ℕ) : ℚ) / (t : ℚ)) := by
      rw [choose_p_mul_eq_choose_mul_prod p a (a - b) hp (Nat.sub_le a b)]
      exact mul_div_cancel_left₀ _ hne'
    rw [hratio', Nat.sub_sub_self hba]
    have hdx : p ^ x ∣ a - b := Nat.dvd_sub hax hbx
    have hcy : (p : ℤ) ^ (y + 1) ∣ ((p * b : ℕ) : ℤ) := by
      rcases hyb with ⟨k, rfl⟩
      refine ⟨(k : ℤ), ?_⟩
      push_cast; ring
    have hcast : ∀ t ∈ USet p (a - b) 1,
        (1 + ((p * b : ℕ) : ℚ) / (t : ℚ)) = (1 + (((p * b : ℕ) : ℤ) : ℚ) / (t : ℚ)) := by
      intro t _; push_cast; rfl
    rw [Finset.prod_congr rfl hcast]
    exact prod_one_add_c_div_pdiv hp hp5 hxy hdx hcy
  · rw [hratio]
    have hcy : (p : ℤ) ^ (y + 1) ∣ ((p * (a - b) : ℕ) : ℤ) := by
      rcases hyd with ⟨k, hk⟩
      refine ⟨(k : ℤ), ?_⟩
      rw [hk]
      push_cast; ring
    have hcast : ∀ t ∈ USet p b 1,
        (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) =
          (1 + (((p * (a - b) : ℕ) : ℤ) : ℚ) / (t : ℚ)) := by
      intro t _; push_cast; rfl
    rw [Finset.prod_congr rfl hcast]
    exact prod_one_add_c_div_pdiv hp hp5 hxy hbx hcy

-- ============================================================
-- Step 9: S_div (terms with p ∣ k) — term-by-term PDiv p (3*r)
-- ============================================================

private lemma PDiv.pow_sub_one {p k : ℕ} {q : ℚ} (hp : p.Prime)
    (h : PDiv p k (q - 1)) : ∀ m : ℕ, PDiv p k (q ^ m - 1)
  | 0 => by simp; exact PDiv.zero p k
  | m + 1 => by
    have ih := PDiv.pow_sub_one hp h m
    have hq0 : PDiv p 0 q := by
      have := (h.mono (Nat.zero_le k)).add hp (PDiv.intCast p 1)
      simpa using this
    have hrew : q ^ (m + 1) - 1 = q * (q ^ m - 1) + (q - 1) := by ring
    rw [hrew]
    exact (hq0.zero_mul ih).add hp h


private lemma factorial_mul_ring_choose (r : ℤ) (n : ℕ) :
    (n.factorial : ℤ) * Ring.choose r n = ∏ i ∈ Finset.range n, (r - (i : ℤ)) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r n
  rw [nsmul_eq_mul] at h1
  rw [← h1]
  clear h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Finset.prod_range_succ, ← ih]
    simp only [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one]

private lemma ring_choose_add_sub_one_eq_prod (X : ℤ) (l : ℕ) :
    (l.factorial : ℤ) * Ring.choose (X + (l : ℤ) - 1) l = ∏ t ∈ Finset.range l, (X + (t : ℤ)) := by
  rw [factorial_mul_ring_choose]
  refine Finset.prod_bij (fun i _ => l - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
  · intro t ht; rw [Finset.mem_range] at ht; exact ⟨l - 1 - t, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi; rw [Finset.mem_range] at hi
    have hcast : ((l - 1 - i : ℕ) : ℤ) = (l : ℤ) - 1 - (i : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]; ring


private noncomputable def negBinomSeries (c : ℤ) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if k ∣ m then ((Ring.choose (c + ((m / k : ℕ) : ℤ) - 1) (m / k) : ℤ) : ℚ) else 0

private lemma negBinomSeries_constantCoeff (c : ℤ) (k : ℕ) :
    PowerSeries.constantCoeff (negBinomSeries c k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, negBinomSeries, PowerSeries.coeff_mk]
  simp

private lemma hockey_stick_ring_choose (c : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ Finset.range m, Ring.choose (c + (t : ℤ) - 1) t = Ring.choose (c + (m : ℤ) - 1) (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [Finset.sum_range_succ, ih (by omega)]
      have h1 := Ring.choose_succ_succ (c + (m : ℤ) - 1) (m - 1)
      rw [show m - 1 + 1 = m by omega] at h1
      have h2 : c + (m : ℤ) - 1 + 1 = c + ((m + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [h2] at h1
      rw [show m + 1 - 1 = m by omega]
      linarith

private lemma negBinomSeries_logDeriv (c : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.X * PowerSeries.derivative ℚ (negBinomSeries c k) =
      negBinomSeries c k * PowerSeries.mk (fun m => if m > 0 ∧ k ∣ m then (((k : ℤ) * c : ℤ) : ℚ) else 0) := by
  ext n
  by_cases hn0 : n = 0
  · subst hn0
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    simp
  have hcast_n : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
  rw [show n = (n - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    show n - 1 + 1 = n by omega, hcast_n, negBinomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  by_cases hkn : k ∣ n
  · rw [if_pos hkn]
    rcases hkn with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      rw [this, mul_zero] at hn0; exact hn0 rfl
    rw [Nat.mul_div_cancel_left m (by omega : 0 < k)]
    have hsum : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k * m),
          (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
              ((Ring.choose (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
          (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0)) =
        (((k : ℤ) * c : ℤ) : ℚ) * ∑ t ∈ Finset.range m, ((Ring.choose (c + (t : ℤ) - 1) t : ℤ) : ℚ) := by
      rw [Finset.mul_sum]
      have hfilter : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k * m),
            (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
                ((Ring.choose (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
            (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0)) =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k * m)).filter (fun p => p.2 > 0 ∧ k ∣ p.2),
            (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
                ((Ring.choose (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
            (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [PowerSeries.coeff_mk]
        split_ifs <;> simp
      rw [hfilter]
      refine Finset.sum_bij (fun p _ => p.1 / k) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [Finset.mem_range]
        rcases hp.2.2 with ⟨j, hj⟩
        have hp1 : p.1 = k * (m - j) := by
          have : k * j ≤ k * m := by omega
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hp1, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
        have hj1 : 1 ≤ j := by
          by_contra h0; have : j = 0 := by omega
          rw [this, mul_zero] at hj; omega
        omega
      · intro a ha b hb hab
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
        have hka : k ∣ a.1 := (Nat.dvd_add_left ha.2.2).mp (ha.1.symm ▸ dvd_mul_right k m)
        have hkb : k ∣ b.1 := (Nat.dvd_add_left hb.2.2).mp (hb.1.symm ▸ dvd_mul_right k m)
        have h1 : a.1 = b.1 := by
          rw [← Nat.mul_div_cancel' hka, ← Nat.mul_div_cancel' hkb, hab]
        exact Prod.ext h1 (by omega)
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨(k * t, k * (m - t)), ?_, Nat.mul_div_cancel_left t (by omega : 0 < k)⟩
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by rw [← mul_add, Nat.add_sub_of_le (by omega)],
          ⟨Nat.mul_pos (by omega) (by omega), dvd_mul_right k (m - t)⟩⟩
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hkp1 : k ∣ p.1 := (Nat.dvd_add_left hp.2.2).mp (hp.1.symm ▸ dvd_mul_right k m)
        simp only [PowerSeries.coeff_mk, if_pos hkp1, if_pos hp.2, mul_comm]
    rw [hsum, ← Int.cast_sum, hockey_stick_ring_choose c m hm1]
    have hmul_z : (m : ℤ) * Ring.choose (c + (m : ℤ) - 1) m =
        c * Ring.choose (c + (m : ℤ) - 1) (m - 1) := by
      have hf0 : ((m - 1).factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      apply mul_left_cancel₀ hf0
      have ha := ring_choose_add_sub_one_eq_prod c m
      have hb := ring_choose_add_sub_one_eq_prod (c + 1) (m - 1)
      rw [show (c + 1) + ((m - 1 : ℕ) : ℤ) - 1 = c + (m : ℤ) - 1 by
        rw [Nat.cast_sub hm1, Nat.cast_one]; ring] at hb
      have hfac : (m.factorial : ℤ) = ((m - 1).factorial : ℤ) * (m : ℤ) := by
        have : m.factorial = m * (m - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, Nat.factorial_succ]
          rw [Nat.sub_add_cancel hm1]
        exact_mod_cast this.trans (mul_comm _ _)
      have hprod : (∏ t ∈ Finset.range m, (c + (t : ℤ))) =
          c * ∏ t ∈ Finset.range (m - 1), ((c + 1) + (t : ℤ)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm1, Finset.prod_range_succ']
        simp only [Nat.cast_zero, add_zero, mul_comm c]
        congr 1
        refine Finset.prod_congr rfl fun t _ => by push_cast; ring
      calc ((m - 1).factorial : ℤ) * ((m : ℤ) * Ring.choose (c + (m : ℤ) - 1) m)
          = (m.factorial : ℤ) * Ring.choose (c + (m : ℤ) - 1) m := by rw [hfac, mul_assoc]
        _ = ∏ t ∈ Finset.range m, (c + (t : ℤ)) := ha
        _ = c * ∏ t ∈ Finset.range (m - 1), ((c + 1) + (t : ℤ)) := hprod
        _ = c * (((m - 1).factorial : ℤ) * Ring.choose (c + (m : ℤ) - 1) (m - 1)) := by rw [← hb]
        _ = ((m - 1).factorial : ℤ) * (c * Ring.choose (c + (m : ℤ) - 1) (m - 1)) := by ring
    have hmul_q : (m : ℚ) * ((Ring.choose (c + (m : ℤ) - 1) m : ℤ) : ℚ) =
        (c : ℚ) * ((Ring.choose (c + (m : ℤ) - 1) (m - 1) : ℤ) : ℚ) := by exact_mod_cast hmul_z
    rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    linear_combination (k : ℚ) * hmul_q
  · rw [if_neg hkn, zero_mul]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [PowerSeries.coeff_mk]
    split_ifs with h1 h2
    · exact absurd (hp.symm ▸ dvd_add h1 h2.2) hkn
    · simp
    · simp
    · simp

private lemma logDeriv_unique_up_to {E₁ E₂ G₁ G₂ : PowerSeries ℚ} (N : ℕ)
    (hc1 : PowerSeries.constantCoeff E₁ = 1) (hc2 : PowerSeries.constantCoeff E₂ = 1)
    (hD1 : PowerSeries.X * PowerSeries.derivative ℚ E₁ = E₁ * G₁)
    (hD2 : PowerSeries.X * PowerSeries.derivative ℚ E₂ = E₂ * G₂)
    (hG0 : PowerSeries.constantCoeff G₁ = 0)
    (hGeq : ∀ m ≤ N, PowerSeries.coeff m G₁ = PowerSeries.coeff m G₂) :
    ∀ m ≤ N, PowerSeries.coeff m E₁ = PowerSeries.coeff m E₂ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hc1, hc2]
    · have h1 := congrArg (PowerSeries.coeff m) hD1
      have h2 := congrArg (PowerSeries.coeff m) hD2
      have hm_cast : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
      rw [show m = (m - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        show m - 1 + 1 = m by omega, hm_cast, PowerSeries.coeff_mul] at h1 h2
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      apply mul_right_cancel₀ hm_ne
      rw [h1, h2]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      by_cases hq2 : q.2 = 0
      · have hG1z : PowerSeries.coeff 0 G₁ = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, hG0]
        have hG2z : PowerSeries.coeff 0 G₂ = 0 := by rw [← hGeq 0 (by omega), hG1z]
        rw [hq2, hG1z, hG2z, mul_zero, mul_zero]
      · rw [ih q.1 (by omega) (by omega), hGeq q.2 (by omega)]

private lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℚ) (g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, PowerSeries.X * PowerSeries.derivative ℚ (f i) = f i * g i) :
    PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz]
    simp only [smul_eq_mul]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hrew : PowerSeries.X * (f a * PowerSeries.derivative ℚ (∏ i ∈ s, f i) +
          (∏ i ∈ s, f i) * PowerSeries.derivative ℚ (f a)) =
        (PowerSeries.X * PowerSeries.derivative ℚ (f a)) * (∏ i ∈ s, f i) +
        f a * (PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, f i)) := by ring
    rw [hrew, h1, h2]; ring



-- ============================================================
-- Step A: Integer formula cNat(m, n), Gauss & Kazandzidis congruences, and cL carries
-- ============================================================

private def cNat (m n : ℕ) : ℕ :=
  ∏ j ∈ Finset.Icc 1 (m - 1), ((j + 1) * n - 1).choose (n - 1)

private lemma cNat_one (n : ℕ) : cNat 1 n = 1 := by
  simp [cNat]

private lemma cNat_pos (m n : ℕ) (hn : 1 ≤ n) : 0 < cNat m n := by
  refine Finset.prod_pos fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have hle : n ≤ (j + 1) * n := by nlinarith
  exact Nat.choose_pos (by omega)

private lemma cNat_cast_eq (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (cNat m n : ℚ) = OMA.S_oeis_a229452.c m n := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp only [zero_add, cNat_one, Nat.cast_one, OMA.S_oeis_a229452.c, one_mul, Nat.factorial_one,
        pow_one]
      have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hfn]
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hstep : cNat (m + 1) n = ((m + 1) * n - 1).choose (n - 1) * cNat m n := by
        simp only [cNat, Nat.add_sub_cancel, hIcc]
        rw [Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
      rw [hstep, Nat.cast_mul, ih hm1, OMA.S_oeis_a229452.c, OMA.S_oeis_a229452.c]
      have hch_nat : ((m + 1) * n - 1).choose (n - 1) * ((n - 1).factorial * (m * n).factorial) =
          ((m + 1) * n - 1).factorial := by
        have hle : n ≤ (m + 1) * n := by nlinarith
        have h := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ (m + 1) * n - 1 by omega)
        have hsub : (m + 1) * n - 1 - (n - 1) = m * n := by
          have : (m + 1) * n = m * n + n := by ring
          omega
        rwa [hsub, mul_assoc] at h
      have hfac_n : n.factorial = n * (n - 1).factorial := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.factorial_succ]
        rw [Nat.sub_add_cancel hn]
      have hfac_mn : ((m + 1) * n).factorial = ((m + 1) * n) * ((m + 1) * n - 1).factorial := by
        have hpos : 1 ≤ (m + 1) * n := by nlinarith
        conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.factorial_succ]
        rw [Nat.sub_add_cancel hpos]
      have hch_q : (((m + 1) * n - 1).choose (n - 1) : ℚ) *
            (((n - 1).factorial : ℚ) * ((m * n).factorial : ℚ)) =
          (((m + 1) * n - 1).factorial : ℚ) := by exact_mod_cast hch_nat
      have hfn_q : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by exact_mod_cast hfac_n
      have hfmn_q : (((m + 1) * n).factorial : ℚ) =
          ((m + 1 : ℕ) : ℚ) * (n : ℚ) * (((m + 1) * n - 1).factorial : ℚ) := by
        have := congrArg (Nat.cast (R := ℚ)) hfac_mn
        simpa [Nat.cast_mul, mul_assoc] using this
      have hfm_q : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have h0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h3 : ((m * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h4 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h5 : (n : ℚ) ≠ 0 := by positivity
      rw [hfm_q, hfmn_q, pow_succ]
      have hch_div : (((m + 1) * n - 1).choose (n - 1) : ℚ) =
          (((m + 1) * n - 1).factorial : ℚ) / (((n - 1).factorial : ℚ) * ((m * n).factorial : ℚ)) := by
        rw [eq_div_iff (mul_ne_zero h2 h3)]; exact hch_q
      rw [hch_div, hfn_q]
      field_simp [h0, h1, h2, h3, h4, h5]

private lemma choose_mul_sub_one_ratio {p j M : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (hM : 1 ≤ M) :
    ((((j + 1) * (p * M) - 1).choose (p * M - 1) : ℕ) : ℚ) /
      ((((j + 1) * M - 1).choose (M - 1) : ℕ) : ℚ) =
    (((p * ((j + 1) * M)).choose (p * M) : ℕ) : ℚ) /
      ((((j + 1) * M).choose M : ℕ) : ℚ) := by
  have h1 : ((j + 1) * M) * ((j + 1) * M - 1).choose (M - 1) = M * ((j + 1) * M).choose M := by
    have h := Nat.add_one_mul_choose_eq ((j + 1) * M - 1) (M - 1)
    rw [Nat.sub_add_cancel (by nlinarith), Nat.sub_add_cancel hM] at h
    linarith
  have h2 : (p * ((j + 1) * M)) * ((j + 1) * (p * M) - 1).choose (p * M - 1) =
      (p * M) * (p * ((j + 1) * M)).choose (p * M) := by
    have hpM : 1 ≤ p * M := Nat.mul_pos hp.pos hM
    have h := Nat.add_one_mul_choose_eq (p * ((j + 1) * M) - 1) (p * M - 1)
    have hrew : p * ((j + 1) * M) = (j + 1) * (p * M) := by ring
    rw [Nat.sub_add_cancel (by nlinarith), Nat.sub_add_cancel hpM, hrew] at h
    rw [hrew]; linarith
  have h1q : (((j + 1) * M : ℕ) : ℚ) * ((((j + 1) * M - 1).choose (M - 1) : ℕ) : ℚ) =
      (M : ℚ) * ((((j + 1) * M).choose M : ℕ) : ℚ) := by exact_mod_cast h1
  have h2q : ((p * ((j + 1) * M) : ℕ) : ℚ) * ((((j + 1) * (p * M) - 1).choose (p * M - 1) : ℕ) : ℚ) =
      ((p * M : ℕ) : ℚ) * (((p * ((j + 1) * M)).choose (p * M) : ℕ) : ℚ) := by exact_mod_cast h2
  have hleM : M ≤ (j + 1) * M := by nlinarith
  have ha0 : ((((j + 1) * M - 1).choose (M - 1) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hb0 : ((((j + 1) * M).choose M : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hleM).ne'
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1q' : ((j : ℚ) + 1) * ((((j + 1) * M - 1).choose (M - 1) : ℕ) : ℚ) =
      ((((j + 1) * M).choose M : ℕ) : ℚ) := by
    apply mul_left_cancel₀ hM0
    push_cast at h1q
    linarith
  have h2q' : ((j : ℚ) + 1) * ((((j + 1) * (p * M) - 1).choose (p * M - 1) : ℕ) : ℚ) =
      (((p * ((j + 1) * M)).choose (p * M) : ℕ) : ℚ) := by
    apply mul_left_cancel₀ (mul_ne_zero hp0 hM0)
    push_cast at h2q
    linarith
  rw [div_eq_div_iff ha0 hb0, ← h1q', ← h2q']
  ring

private lemma cNat_ratio_pdiv_all_primes {p m s M : ℕ} (hp : p.Prime)
    (hs : 1 ≤ s) (hM : 1 ≤ M) (hMd : p ^ (s - 1) ∣ M) :
    PDiv p s ((cNat m (p * M) : ℚ) / (cNat m M : ℚ) - 1) := by
  have hprod : (cNat m (p * M) : ℚ) / (cNat m M : ℚ) =
      ∏ j ∈ Finset.Icc 1 (m - 1),
        ((((j + 1) * (p * M) - 1).choose (p * M - 1) : ℕ) : ℚ) /
          ((((j + 1) * M - 1).choose (M - 1) : ℕ) : ℚ) := by
    simp only [cNat, Nat.cast_prod, Finset.prod_div_distrib]
  rw [hprod]
  apply PDiv.finset_prod_sub_one hp
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [choose_mul_sub_one_ratio hp hj.1 hM]
  have hba : M ≤ (j + 1) * M := by nlinarith
  have hne : ((((j + 1) * M).choose M : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hba).ne'
  rw [choose_p_mul_eq_choose_mul_prod p ((j + 1) * M) M hp hba, mul_div_cancel_left₀ _ hne]
  apply prod_one_add_sub_one hp
  intro t ht
  have htm := mem_USet.mp ht
  have hsub : (j + 1) * M - M = j * M := by
    have : (j + 1) * M = j * M + M := by ring
    omega
  rw [hsub]
  have hdvd : p ^ s ∣ p * (j * M) := by
    have h1 : p ^ s = p * p ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel hs]
    rw [h1]
    exact Nat.mul_dvd_mul_left p (dvd_mul_of_dvd_right hMd j)
  exact (PDiv.natCast_pow_dvd hdvd).div_nat_coprime (coprime_of_not_dvd hp htm.2)

private lemma cNat_gauss_dvd {p m s a : ℕ} (hp : p.Prime) (hs : 1 ≤ s) :
    ((p : ℤ) ^ s) ∣ ((cNat m (a * p ^ s) : ℤ) - (cNat m (a * p ^ (s - 1)) : ℤ)) := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  set M := a * p ^ (s - 1)
  have hM1 : 1 ≤ M := Nat.mul_pos (by omega) (pow_pos hp.pos _)
  have hNpM : a * p ^ s = p * M := by
    simp only [M, mul_comm p, mul_assoc, ← pow_succ, Nat.sub_add_cancel hs]
  rw [hNpM]
  apply PDiv.int_dvd_of_pdiv hp
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have hc0 : (cNat m M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (cNat_pos m M hM1).ne'
  have hrew : (cNat m (p * M) : ℚ) - (cNat m M : ℚ) =
      (cNat m M : ℚ) * ((cNat m (p * M) : ℚ) / (cNat m M : ℚ) - 1) := by
    field_simp [hc0]
  rw [hrew]
  exact (PDiv.natCast p (cNat m M)).zero_mul (cNat_ratio_pdiv_all_primes hp hs hM1 (dvd_mul_left _ _))

private lemma cNat_ratio_kazandzidis {p m s M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hs : 1 ≤ s) (hM : 1 ≤ M) (hMd : p ^ (s - 1) ∣ M) :
    PDiv p (3 * s) ((cNat m (p * M) : ℚ) / (cNat m M : ℚ) - 1) := by
  have hprod : (cNat m (p * M) : ℚ) / (cNat m M : ℚ) =
      ∏ j ∈ Finset.Icc 1 (m - 1),
        ((((j + 1) * (p * M) - 1).choose (p * M - 1) : ℕ) : ℚ) /
          ((((j + 1) * M - 1).choose (M - 1) : ℕ) : ℚ) := by
    simp only [cNat, Nat.cast_prod, Finset.prod_div_distrib]
  rw [hprod]
  apply PDiv.finset_prod_sub_one hp
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [choose_mul_sub_one_ratio hp hj.1 hM]
  have h := kazandzidis_choose_pdiv (p := p) (a := (j + 1) * M) (b := M)
    (x := s - 1) (y := s - 1) hp hp5 (by nlinarith) le_rfl
    (dvd_mul_of_dvd_right hMd (j + 1)) hMd (Or.inr (Or.inl hMd))
  rwa [show 2 * (s - 1) + (s - 1) + 3 = 3 * s by omega] at h

private def cL (p L k : ℕ) : ℕ :=
  #{i ∈ Finset.Ico 1 L | p ^ i ≤ 2 * (k % p ^ i)}

private lemma cL_le_padicValNat_cNat {p m L M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hm : 2 ≤ m) (hM : 1 ≤ M) :
    cL p L M ≤ padicValNat p (cNat m M) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1mem : 1 ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hdvd : (2 * M - 1).choose (M - 1) ∣ cNat m M := by
    simpa only [cNat] using Finset.dvd_prod_of_mem (fun j => ((j + 1) * M - 1).choose (M - 1)) h1mem
  have hv_le : padicValNat p ((2 * M - 1).choose (M - 1)) ≤ padicValNat p (cNat m M) :=
    (padicValNat_dvd_iff_le (cNat_pos m M hM).ne').mp (dvd_trans pow_padicValNat_dvd hdvd)
  have h2eq : 2 * (2 * M - 1).choose (M - 1) = (2 * M).choose M := by
    have h := Nat.add_one_mul_choose_eq (2 * M - 1) (M - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * M), Nat.sub_add_cancel hM] at h
    have hM0 : 0 < M := by omega
    apply Nat.eq_of_mul_eq_mul_left hM0
    linarith
  have hv_eq : padicValNat p ((2 * M - 1).choose (M - 1)) = padicValNat p ((2 * M).choose M) := by
    have hch_ne : (2 * M - 1).choose (M - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hnd2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [← h2eq, padicValNat.mul (by omega : 2 ≠ 0) hch_ne,
      padicValNat.eq_zero_of_not_dvd hnd2, zero_add]
  have hv_kum : padicValNat p ((2 * M).choose M) =
      #{i ∈ Finset.Ico 1 (max L (Nat.log p (2 * M) + 1)) | p ^ i ≤ M % p ^ i + M % p ^ i} := by
    have h := padicValNat_choose' (p := p) (n := M) (k := M) (b := max L (Nat.log p (2 * M) + 1))
      (by rw [← two_mul]; omega)
    rwa [← two_mul] at h
  have hsub : {i ∈ Finset.Ico 1 L | p ^ i ≤ 2 * (M % p ^ i)} ⊆
      {i ∈ Finset.Ico 1 (max L (Nat.log p (2 * M) + 1)) | p ^ i ≤ M % p ^ i + M % p ^ i} := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    exact ⟨⟨hi.1.1, by omega⟩, by omega⟩
  calc cL p L M ≤ #{i ∈ Finset.Ico 1 (max L (Nat.log p (2 * M) + 1)) | p ^ i ≤ M % p ^ i + M % p ^ i} :=
        Finset.card_le_card hsub
    _ = padicValNat p ((2 * M).choose M) := hv_kum.symm
    _ = padicValNat p ((2 * M - 1).choose (M - 1)) := hv_eq.symm
    _ ≤ padicValNat p (cNat m M) := hv_le

private lemma cNat_pdiv_cL {p m L M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hm : 2 ≤ m) (hM : 1 ≤ M) :
    PDiv p (cL p L M) (cNat m M : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  apply PDiv.natCast_pow_dvd
  rw [padicValNat_dvd_iff_le (cNat_pos m M hM).ne']
  exact cL_le_padicValNat_cNat hp hp5 hm hM

private lemma cNat_sub_pdiv {p m L s M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hm : 2 ≤ m) (hs : 1 ≤ s) (hM : 1 ≤ M) (hMd : p ^ (s - 1) ∣ M) :
    PDiv p (3 * s + cL p L M) ((cNat m (p * M) : ℚ) - (cNat m M : ℚ)) := by
  have hc0 : (cNat m M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (cNat_pos m M hM).ne'
  have hrew : (cNat m (p * M) : ℚ) - (cNat m M : ℚ) =
      (cNat m M : ℚ) * ((cNat m (p * M) : ℚ) / (cNat m M : ℚ) - 1) := by
    field_simp [hc0]
  rw [hrew, add_comm]
  exact (cNat_pdiv_cL hp hp5 hm hM).mul (cNat_ratio_kazandzidis hp hp5 hs hM hMd)

-- ============================================================
-- Step B: Mobius inversion & integrality of A and zpowS A e
-- ============================================================

private def S_mob (m k : ℕ) : ℤ :=
  ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℤ) * (cNat m x.2 : ℤ)

private lemma S_mob_dvd_prime_pow {m p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((p : ℤ) ^ padicValNat p k) ∣ S_mob m k := by
  have : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p k
  by_cases hs : s = 0
  · simp [hs]
  have hs1 : 1 ≤ s := by omega
  set m0 := k / p ^ s
  have hk_eq : k = m0 * p ^ s := (Nat.div_mul_cancel pow_padicValNat_dvd).symm
  have hm0_pos : 1 ≤ m0 := Nat.div_pos (Nat.le_of_dvd (by omega) pow_padicValNat_dvd) (pow_pos hp.pos s)
  have hm0_ndvd : ¬ p ∣ m0 := by
    intro hd
    have hd1 : p ^ (s + 1) ∣ k := by
      rw [hk_eq, pow_succ, mul_comm (p ^ s) p]
      exact Nat.mul_dvd_mul_right hd (p ^ s)
    have := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp hd1
    omega
  have hsum_eq : S_mob m k = ∑ y ∈ m0.divisorsAntidiagonal,
      (μ y.1 : ℤ) * ((cNat m (y.2 * p ^ s) : ℤ) - (cNat m (y.2 * p ^ (s - 1)) : ℤ)) := by
    simp only [S_mob]
    have hfilter : (∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℤ) * (cNat m x.2 : ℤ)) =
        ∑ x ∈ k.divisorsAntidiagonal.filter (fun x => ¬ p ^ 2 ∣ x.1),
          (μ x.1 : ℤ) * (cNat m x.2 : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h
      · have hnsq : ¬ Squarefree x.1 := fun hsq =>
          hp.ne_one (isUnit_iff_eq_one.mp (hsq p (by simpa [sq] using h)))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zero_mul]
      · rfl
    rw [hfilter]
    have hpart : k.divisorsAntidiagonal.filter (fun x => ¬ p ^ 2 ∣ x.1) =
        (m0.divisorsAntidiagonal.image (fun y => (y.1, y.2 * p ^ s))) ∪
        (m0.divisorsAntidiagonal.image (fun y => (y.1 * p, y.2 * p ^ (s - 1)))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_union, Finset.mem_image,
        Prod.exists]
      constructor
      · rintro ⟨⟨hab, _⟩, hnp2⟩
        by_cases hpa : p ∣ a
        · rcases hpa with ⟨a0, rfl⟩
          have ha0_ndvd : ¬ p ∣ a0 := fun hd => hnp2 (by rw [sq]; exact Nat.mul_dvd_mul_left p hd)
          have hps_b : p ^ (s - 1) ∣ b := by
            have h1 : p ^ s ∣ p * a0 * b := by rw [hab, hk_eq]; exact dvd_mul_left _ _
            rw [show p ^ s = p * p ^ (s - 1) by rw [← pow_succ', Nat.sub_add_cancel hs1], mul_assoc] at h1
            have h2 := (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
            exact ((hp.coprime_iff_not_dvd.mpr ha0_ndvd).pow_left (s - 1)).dvd_of_dvd_mul_left h2
          rcases hps_b with ⟨b0, rfl⟩
          right
          refine ⟨a0, b0, ⟨?_, by omega⟩, by simp [mul_comm]⟩
          apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos s)
          calc a0 * b0 * p ^ s = a0 * b0 * (p * p ^ (s - 1)) := by rw [← pow_succ', Nat.sub_add_cancel hs1]
            _ = p * a0 * (p ^ (s - 1) * b0) := by ring
            _ = k := hab
            _ = m0 * p ^ s := hk_eq
        · have hps_b : p ^ s ∣ b := by
            have h1 : p ^ s ∣ a * b := by rw [hab, hk_eq]; exact dvd_mul_left _ _
            exact ((hp.coprime_iff_not_dvd.mpr hpa).pow_left s).dvd_of_dvd_mul_left h1
          rcases hps_b with ⟨b0, rfl⟩
          left
          refine ⟨a, b0, ⟨?_, by omega⟩, by simp [mul_comm]⟩
          apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos s)
          calc a * b0 * p ^ s = a * (p ^ s * b0) := by ring
            _ = k := hab
            _ = m0 * p ^ s := hk_eq
      · rintro (⟨a0, b0, ⟨hab0, _⟩, heq⟩ | ⟨a0, b0, ⟨hab0, _⟩, heq⟩)
        · injection heq with ha hb; subst ha hb
          refine ⟨⟨?_, by omega⟩, ?_⟩
          · rw [hk_eq, ← hab0]; ring
          · intro hd
            have hpa : p ∣ a0 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
            exact hm0_ndvd (dvd_trans hpa ⟨b0, hab0.symm⟩)
        · injection heq with ha hb; subst ha hb
          refine ⟨⟨?_, by omega⟩, ?_⟩
          · calc a0 * p * (b0 * p ^ (s - 1)) = (a0 * b0) * (p * p ^ (s - 1)) := by ring
              _ = m0 * p ^ s := by rw [hab0, ← pow_succ', Nat.sub_add_cancel hs1]
              _ = k := hk_eq.symm
          · intro hd
            rw [sq] at hd
            have hpa : p ∣ a0 := (Nat.mul_dvd_mul_iff_right hp.pos).mp hd
            exact hm0_ndvd (dvd_trans hpa ⟨b0, hab0.symm⟩)
    have hdisj : Disjoint (m0.divisorsAntidiagonal.image (fun y => (y.1, y.2 * p ^ s)))
        (m0.divisorsAntidiagonal.image (fun y => (y.1 * p, y.2 * p ^ (s - 1)))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Nat.mem_divisorsAntidiagonal, Prod.exists] at hx1 hx2
      rcases hx1 with ⟨a1, b1, ⟨hab1, _⟩, rfl⟩
      rcases hx2 with ⟨a2, b2, ⟨_, _⟩, heq⟩
      have ha : a2 * p = a1 := congrArg Prod.fst heq
      exact hm0_ndvd (dvd_trans ⟨a2, by linarith⟩ ⟨b1, hab1.symm⟩)
    rw [hpart, Finset.sum_union hdisj]
    have hinj1 : Set.InjOn (fun y : ℕ × ℕ => (y.1, y.2 * p ^ s)) m0.divisorsAntidiagonal := by
      intro x _ y _ hxy
      rcases Prod.mk.inj hxy with ⟨h1, h2⟩
      exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos s) h2)
    have hinj2 : Set.InjOn (fun y : ℕ × ℕ => (y.1 * p, y.2 * p ^ (s - 1))) m0.divisorsAntidiagonal := by
      intro x _ y _ hxy
      rcases Prod.mk.inj hxy with ⟨h1, h2⟩
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos h1) (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h2)
    rw [Finset.sum_image hinj1, Finset.sum_image hinj2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hy
    have hcop_y : Nat.Coprime y.1 p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd; exact hm0_ndvd (dvd_trans hd ⟨y.2, hy.1.symm⟩)
    have hmu : (μ (y.1 * p) : ℤ) = -(μ y.1 : ℤ) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_y,
        ArithmeticFunction.moebius_apply_prime hp]
      ring
    rw [hmu]; ring
  rw [hsum_eq]
  exact Finset.dvd_sum fun y _ => dvd_mul_of_dvd_right (cNat_gauss_dvd hp hs1) _

private lemma S_mob_dvd_self (m k : ℕ) (hk : 1 ≤ k) : (k : ℤ) ∣ S_mob m k := by
  by_cases h0 : S_mob m k = 0
  · rw [h0]; exact dvd_zero _
  have habs : k ∣ (S_mob m k).natAbs := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (Int.natAbs_ne_zero.mpr h0)]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      have hd := S_mob_dvd_prime_pow (m := m) hp hk
      have hd_nat : p ^ padicValNat p k ∣ (S_mob m k).natAbs := by
        rwa [← Int.natCast_dvd, Int.natCast_pow]
      exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr h0)).mp hd_nat
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Int.natCast_dvd.mpr habs

private def bMob (m k : ℕ) : ℤ := S_mob m k / (k : ℤ)

private lemma sum_divisors_mul_bMob (m n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (d : ℤ) * bMob m d = (cNat m n : ℤ) := by
  have h1 : ∀ k > 0, ∑ d ∈ k.divisors, S_mob m d = (cNat m k : ℤ) :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)).mpr (fun _ _ => rfl)
  rw [← h1 n (by omega)]
  refine Finset.sum_congr rfl fun d hd => ?_
  exact Int.mul_ediv_cancel' (S_mob_dvd_self m d (Nat.pos_of_mem_divisors hd))

private lemma A_coeff_int {m : ℕ} (hm : 1 ≤ m) {A : PowerSeries ℚ}
    (hc : PowerSeries.constantCoeff A = 1)
    (hD : PowerSeries.X * PowerSeries.derivative ℚ A =
      A * PowerSeries.mk (fun k => if k = 0 then 0 else OMA.S_oeis_a229452.c m k)) :
    ∀ N : ℕ, ∃ z : ℤ, PowerSeries.coeff N A = z := by
  intro N
  set E_tr : PowerSeries ℚ := ∏ k ∈ Finset.Icc 1 N, negBinomSeries (bMob m k) k
  have hE_tr_c : PowerSeries.constantCoeff E_tr = 1 := by
    simp only [E_tr, map_prod]
    exact Finset.prod_eq_one fun k _ => negBinomSeries_constantCoeff (bMob m k) k
  have hE_tr_D : PowerSeries.X * PowerSeries.derivative ℚ E_tr =
      E_tr * ∑ k ∈ Finset.Icc 1 N,
        PowerSeries.mk (fun j => if j > 0 ∧ k ∣ j then (((k : ℤ) * bMob m k : ℤ) : ℚ) else 0) :=
    derivative_finset_prod (Finset.Icc 1 N) _ _ fun k hk =>
      negBinomSeries_logDeriv (bMob m k) k (Finset.mem_Icc.mp hk).1
  have hagree : PowerSeries.coeff N A = PowerSeries.coeff N E_tr := by
    refine logDeriv_unique_up_to N hc hE_tr_c hD hE_tr_D ?_ ?_ N le_rfl
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; simp
    · intro k hk
      rw [PowerSeries.coeff_mk, map_sum]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [if_neg hk0, ← cNat_cast_eq m k hm (by omega)]
        have hsum : (∑ j ∈ Finset.Icc 1 N,
              PowerSeries.coeff k (PowerSeries.mk fun t => if t > 0 ∧ j ∣ t then (((j : ℤ) * bMob m j : ℤ) : ℚ) else 0)) =
            ∑ j ∈ k.divisors, (((j : ℤ) * bMob m j : ℤ) : ℚ) := by
          simp only [PowerSeries.coeff_mk]
          have hsub : k.divisors ⊆ Finset.Icc 1 N := by
            intro j hj
            rw [Finset.mem_Icc]
            exact ⟨Nat.pos_of_mem_divisors hj, le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hj)) hk⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun j hj => ?_
            rw [if_pos ⟨by omega, Nat.dvd_of_mem_divisors hj⟩]
          · intro j _ hj_not
            rw [if_neg]
            intro ⟨_, hdiv⟩
            exact hj_not (Nat.mem_divisors.mpr ⟨hdiv, hk0⟩)
        rw [hsum, ← Int.cast_sum, sum_divisors_mul_bMob m k (by omega)]
        simp
  obtain ⟨g, hg⟩ : E_tr ∈ (PowerSeries.map (Int.castRingHom ℚ)).range :=
    prod_mem fun k _ => ⟨PowerSeries.mk fun t =>
      if k ∣ t then Ring.choose (bMob m k + ((t / k : ℕ) : ℤ) - 1) (t / k) else 0,
      by ext; simp only [negBinomSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk]; split_ifs <;> simp⟩
  exact ⟨PowerSeries.coeff N g, by rw [hagree, ← hg, PowerSeries.coeff_map]; rfl⟩

private lemma zpowS_coeff_int {m : ℕ} (hm : 1 ≤ m) {A : PowerSeries ℚ}
    (hc : PowerSeries.constantCoeff A = 1)
    (hD : PowerSeries.X * PowerSeries.derivative ℚ A =
      A * PowerSeries.mk (fun k => if k = 0 then 0 else OMA.S_oeis_a229452.c m k))
    (e : ℤ) (t : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff t (OMA.S_oeis_a229452.zpowS A e) = z := by
  choose z hz using A_coeff_int hm hc hD
  have hA : A = PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk z) := by
    ext n; simp [hz]
  obtain ⟨g, hg⟩ : OMA.S_oeis_a229452.zpowS A e ∈ (PowerSeries.map (Int.castRingHom ℚ)).range := by
    unfold OMA.S_oeis_a229452.zpowS
    split_ifs
    · exact pow_mem (RingHom.mem_range.2 ⟨_, hA.symm⟩) _
    have h0 : z 0 = 1 := by
      have := hz 0; rw [PowerSeries.coeff_zero_eq_constantCoeff, hc] at this; exact_mod_cast this.symm
    obtain ⟨h, hh⟩ := ((PowerSeries.isUnit_iff_constantCoeff (φ := PowerSeries.mk z)).mpr
      (by simp [h0])).exists_right_inv
    refine pow_mem (RingHom.mem_range.2 ⟨h, (PowerSeries.eq_inv_iff_mul_eq_one (by simp [hc])).mpr ?_⟩) _
    rw [hA, ← map_mul, mul_comm, hh, map_one]
  exact ⟨PowerSeries.coeff t g, by rw [← hg, PowerSeries.coeff_map]; rfl⟩

-- ============================================================
-- Step C: Log-derivative of zpowS, Frob, expTrunc, and Dwork split
-- ============================================================

private noncomputable def Lderiv (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (cNat m k : ℚ)

private lemma zpowS_constantCoeff {A : PowerSeries ℚ}
    (hc : PowerSeries.constantCoeff A = 1) (e : ℤ) :
    PowerSeries.constantCoeff (OMA.S_oeis_a229452.zpowS A e) = 1 := by
  unfold OMA.S_oeis_a229452.zpowS
  split_ifs
  · rw [map_pow, hc, one_pow]
  · rw [map_pow, PowerSeries.constantCoeff_inv, hc, inv_one, one_pow]

private lemma inv_logDeriv {A G : PowerSeries ℚ}
    (hc : PowerSeries.constantCoeff A = 1)
    (hD : PowerSeries.X * PowerSeries.derivative ℚ A = A * G) :
    PowerSeries.X * PowerSeries.derivative ℚ A⁻¹ = A⁻¹ * (-G) := by
  have hmul : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A (by rw [hc]; exact one_ne_zero)
  have hmul' : A⁻¹ * A = 1 := PowerSeries.inv_mul_cancel A (by rw [hc]; exact one_ne_zero)
  have h0 : PowerSeries.derivative ℚ (A * A⁻¹) = 0 := by rw [hmul]; simp
  rw [Derivation.leibniz] at h0
  simp only [smul_eq_mul] at h0
  have hX : A * (PowerSeries.X * PowerSeries.derivative ℚ A⁻¹) +
      A⁻¹ * (PowerSeries.X * PowerSeries.derivative ℚ A) = 0 := by
    have := congrArg (PowerSeries.X * ·) h0
    simp only [mul_zero] at this
    calc A * (PowerSeries.X * PowerSeries.derivative ℚ A⁻¹) +
          A⁻¹ * (PowerSeries.X * PowerSeries.derivative ℚ A)
        = PowerSeries.X * (A * PowerSeries.derivative ℚ A⁻¹ + A⁻¹ * PowerSeries.derivative ℚ A) := by ring
      _ = 0 := this
  rw [hD] at hX
  have hX2 : A * (PowerSeries.X * PowerSeries.derivative ℚ A⁻¹) = A * (A⁻¹ * (-G)) := by
    have : A⁻¹ * (A * G) = A * (A⁻¹ * G) := by ring
    rw [this] at hX
    calc A * (PowerSeries.X * PowerSeries.derivative ℚ A⁻¹)
        = -(A * (A⁻¹ * G)) := eq_neg_of_add_eq_zero_left hX
      _ = A * (A⁻¹ * (-G)) := by ring
  calc PowerSeries.X * PowerSeries.derivative ℚ A⁻¹
      = (A⁻¹ * A) * (PowerSeries.X * PowerSeries.derivative ℚ A⁻¹) := by rw [hmul', one_mul]
    _ = A⁻¹ * (A * (PowerSeries.X * PowerSeries.derivative ℚ A⁻¹)) := by ring
    _ = A⁻¹ * (A * (A⁻¹ * (-G))) := by rw [hX2]
    _ = (A⁻¹ * A) * (A⁻¹ * (-G)) := by ring
    _ = A⁻¹ * (-G) := by rw [hmul', one_mul]

private lemma pow_logDeriv {F G : PowerSeries ℚ}
    (hD : PowerSeries.X * PowerSeries.derivative ℚ F = F * G) (n : ℕ) :
    PowerSeries.X * PowerSeries.derivative ℚ (F ^ n) = F ^ n * (PowerSeries.C (n : ℚ) * G) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [PowerSeries.derivative_pow]
    have hpow : F ^ (n - 1) * F = F ^ n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc PowerSeries.X * ((n : PowerSeries ℚ) * F ^ (n - 1) * PowerSeries.derivative ℚ F)
        = PowerSeries.C (n : ℚ) * (F ^ (n - 1) * (PowerSeries.X * PowerSeries.derivative ℚ F)) := by
          rw [← map_natCast PowerSeries.C n]; ring
      _ = PowerSeries.C (n : ℚ) * (F ^ (n - 1) * (F * G)) := by rw [hD]
      _ = (F ^ (n - 1) * F) * (PowerSeries.C (n : ℚ) * G) := by ring
      _ = F ^ n * (PowerSeries.C (n : ℚ) * G) := by rw [hpow]

private lemma zpowS_logDeriv {A G : PowerSeries ℚ}
    (hc : PowerSeries.constantCoeff A = 1)
    (hD : PowerSeries.X * PowerSeries.derivative ℚ A = A * G) (e : ℤ) :
    PowerSeries.X * PowerSeries.derivative ℚ (OMA.S_oeis_a229452.zpowS A e) =
      OMA.S_oeis_a229452.zpowS A e * (PowerSeries.C (e : ℚ) * G) := by
  unfold OMA.S_oeis_a229452.zpowS
  split_ifs with he
  · rw [pow_logDeriv hD e.toNat]
    have hcast : ((e.toNat : ℕ) : ℚ) = (e : ℚ) := by
      have : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he
      exact_mod_cast this
    rw [hcast]
  · rw [pow_logDeriv (inv_logDeriv hc hD) (-e).toNat]
    have hcast : (((-e).toNat : ℕ) : ℚ) = -(e : ℚ) := by
      have : ((-e).toNat : ℤ) = -e := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcast, map_neg]
    ring

private noncomputable def Frob (p : ℕ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if p ∣ k then PowerSeries.coeff (k / p) f else 0

private lemma Frob_constantCoeff (p : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (Frob p f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, Frob, PowerSeries.coeff_mk, if_pos (dvd_zero p),
    Nat.zero_div, PowerSeries.coeff_zero_eq_constantCoeff]

private lemma Frob_eq {p : ℕ} (hp : p.Prime) (f : PowerSeries ℚ) :
    Frob p f = PowerSeries.expand p hp.ne_zero f := by
  ext n; simp [Frob, PowerSeries.coeff_expand]

private lemma Frob_logDeriv {p : ℕ} (hp : p.Prime) (f : PowerSeries ℚ) :
    PowerSeries.X * PowerSeries.derivative ℚ (Frob p f) =
      PowerSeries.C (p : ℚ) * Frob p (PowerSeries.X * PowerSeries.derivative ℚ f) := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul, Frob, PowerSeries.coeff_mk,
      if_pos (dvd_zero p), Nat.zero_div, PowerSeries.coeff_zero_X_mul, mul_zero]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
    simp only [Frob, PowerSeries.coeff_mk]
    by_cases hpn : p ∣ n + 1
    · rw [if_pos hpn, if_pos hpn]
      rcases hpn with ⟨m, hm⟩
      have hm1 : 1 ≤ m := by
        by_contra h0; have : m = 0 := by omega
        rw [this, mul_zero] at hm; omega
      have hdiv : (n + 1) / p = m := by rw [hm, Nat.mul_div_cancel_left m hp.pos]
      rw [hdiv, show m = (m - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, show m - 1 + 1 = m by omega]
      have hcast1 : ((n : ℚ) + 1) = (p : ℚ) * (m : ℚ) := by
        have := congrArg (Nat.cast (R := ℚ)) hm
        simpa [Nat.cast_add, Nat.cast_mul] using this
      have hcast2 : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel hm1
      rw [hcast1, hcast2]; ring
    · rw [if_neg hpn, if_neg hpn, zero_mul, mul_zero]

private noncomputable def Delta (m p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k =>
    if k = 0 then 0
    else if p ∣ k then ((cNat m k : ℚ) - (cNat m (k / p) : ℚ)) / (k : ℚ)
    else (cNat m k : ℚ) / (k : ℚ)

private lemma Delta_constantCoeff (m p : ℕ) : PowerSeries.constantCoeff (Delta m p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, Delta, PowerSeries.coeff_mk]; simp

private lemma Delta_logDeriv_add_Frob (m p : ℕ) :
    PowerSeries.X * PowerSeries.derivative ℚ (Delta m p) + Frob p (Lderiv m) = Lderiv m := by
  ext n
  cases n with
  | zero =>
    rw [map_add, PowerSeries.coeff_zero_X_mul, zero_add, Frob, PowerSeries.coeff_mk,
      if_pos (dvd_zero p), Nat.zero_div, Lderiv, PowerSeries.coeff_mk]
  | succ n =>
    rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [Delta, Frob, Lderiv, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    have hn0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hcast : ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hcast]
    by_cases hpn : p ∣ n + 1
    · rw [if_pos hpn, if_pos hpn]
      have hdiv0 : (n + 1) / p ≠ 0 := by
        rcases hpn with ⟨q, hq⟩
        by_contra h0
        have hp_pos : 0 < p := by
          by_contra hp0; have : p = 0 := by omega
          rw [this, zero_mul] at hq; omega
        rw [hq, Nat.mul_div_cancel_left q hp_pos] at h0
        rw [h0, mul_zero] at hq; omega
      rw [if_neg hdiv0]
      field_simp [hn0]; ring
    · rw [if_neg hpn, if_neg hpn, add_zero]
      field_simp [hn0]

private noncomputable def expTrunc (K : ℕ) (a : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ d ∈ Finset.range (K + 1), PowerSeries.C ((d.factorial : ℚ)⁻¹) * a ^ d

private lemma coeff_pow_eq_zero_of_lt {a : PowerSeries ℚ} (ha : PowerSeries.constantCoeff a = 0)
    (d k : ℕ) (h : k < d) : PowerSeries.coeff k (a ^ d) = 0 := by
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, ha, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

private lemma expTrunc_constantCoeff (K : ℕ) {a : PowerSeries ℚ}
    (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (expTrunc K a) = 1 := by
  simp only [expTrunc, map_sum, map_mul, map_pow, PowerSeries.constantCoeff_C]
  rw [Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one]
  have h0 : (∑ d ∈ Finset.range K, (((d + 1).factorial : ℚ)⁻¹) * (PowerSeries.constantCoeff a) ^ (d + 1)) = 0 :=
    Finset.sum_eq_zero fun d _ => by rw [ha, zero_pow (Nat.succ_ne_zero d), mul_zero]
  rw [h0, zero_add]

private lemma expTrunc_logDeriv_eq_up_to (K : ℕ) {a : PowerSeries ℚ}
    (ha : PowerSeries.constantCoeff a = 0) :
    ∀ k ≤ K,
      PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative ℚ (expTrunc K a)) =
        PowerSeries.coeff k (expTrunc K a * (PowerSeries.X * PowerSeries.derivative ℚ a)) := by
  have hderiv : PowerSeries.derivative ℚ (expTrunc K a) =
      (expTrunc K a - PowerSeries.C ((K.factorial : ℚ)⁻¹) * a ^ K) * PowerSeries.derivative ℚ a := by
    simp only [expTrunc, map_sum]
    rw [Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, map_one,
      Derivation.map_one_eq_zero, add_zero]
    have hterm : ∀ d ∈ Finset.range K,
        PowerSeries.derivative ℚ (PowerSeries.C (((d + 1).factorial : ℚ)⁻¹) * a ^ (d + 1)) =
          PowerSeries.C ((d.factorial : ℚ)⁻¹) * a ^ d * PowerSeries.derivative ℚ a := by
      intro d _
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        PowerSeries.derivative_pow]
      simp only [Nat.add_sub_cancel]
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← map_natCast PowerSeries.C (d + 1)]
      have hd0 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      calc PowerSeries.C (((d + 1 : ℕ) : ℚ)⁻¹ * (d.factorial : ℚ)⁻¹) *
            (PowerSeries.C ((d + 1 : ℕ) : ℚ) * a ^ d * PowerSeries.derivative ℚ a)
          = (PowerSeries.C (((d + 1 : ℕ) : ℚ)⁻¹ * (d.factorial : ℚ)⁻¹) *
              PowerSeries.C ((d + 1 : ℕ) : ℚ)) * a ^ d * PowerSeries.derivative ℚ a := by ring
        _ = PowerSeries.C (((d + 1 : ℕ) : ℚ)⁻¹ * (d.factorial : ℚ)⁻¹ * ((d + 1 : ℕ) : ℚ)) *
              a ^ d * PowerSeries.derivative ℚ a := by rw [← map_mul]
        _ = PowerSeries.C ((d.factorial : ℚ)⁻¹) * a ^ d * PowerSeries.derivative ℚ a := by
              congr 2; field_simp [hd0]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_range_succ, add_sub_cancel_right]
  intro k hk
  have hX : PowerSeries.X * PowerSeries.derivative ℚ (expTrunc K a) =
      expTrunc K a * (PowerSeries.X * PowerSeries.derivative ℚ a) -
      PowerSeries.C ((K.factorial : ℚ)⁻¹) * (a ^ K * (PowerSeries.X * PowerSeries.derivative ℚ a)) := by
    rw [hderiv]; ring
  rw [hX, map_sub, PowerSeries.coeff_C_mul]
  have hrem0 : PowerSeries.coeff k (a ^ K * (PowerSeries.X * PowerSeries.derivative ℚ a)) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, PowerSeries.coeff_zero_X_mul, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt ha K x.1 (by omega), zero_mul]
  rw [hrem0, mul_zero, sub_zero]

private lemma dwork_split_agree {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    {A : PowerSeries ℚ} (hc : PowerSeries.constantCoeff A = 1)
    (hD : PowerSeries.X * PowerSeries.derivative ℚ A =
      A * PowerSeries.mk (fun k => if k = 0 then 0 else OMA.S_oeis_a229452.c m k))
    (s : ℤ) (M K : ℕ) :
    ∀ k ≤ K,
      PowerSeries.coeff k (OMA.S_oeis_a229452.zpowS A (s * (p * M : ℕ))) =
        PowerSeries.coeff k
          (Frob p (OMA.S_oeis_a229452.zpowS A (s * (M : ℕ))) *
            expTrunc K (PowerSeries.C ((s * (p * M : ℕ) : ℤ) : ℚ) * Delta m p)) := by
  have hDA : PowerSeries.X * PowerSeries.derivative ℚ A = A * Lderiv m := by
    rw [hD]; congr 1; ext j
    simp only [Lderiv, PowerSeries.coeff_mk]
    by_cases hj : j = 0
    · simp [hj]
    · rw [if_neg hj, if_neg hj, cNat_cast_eq m j hm (by omega)]
  set E1 := OMA.S_oeis_a229452.zpowS A (s * (p * M : ℕ))
  set F1 := Frob p (OMA.S_oeis_a229452.zpowS A (s * (M : ℕ)))
  set a := PowerSeries.C ((s * (p * M : ℕ) : ℤ) : ℚ) * Delta m p
  set G1 := expTrunc K a
  have ha0 : PowerSeries.constantCoeff a = 0 := by
    simp only [a, map_mul, Delta_constantCoeff, mul_zero]
  have hE1c : PowerSeries.constantCoeff E1 = 1 := zpowS_constantCoeff hc _
  have hF1c : PowerSeries.constantCoeff F1 = 1 := by
    rw [Frob_constantCoeff, zpowS_constantCoeff hc]
  have hG1c : PowerSeries.constantCoeff G1 = 1 := expTrunc_constantCoeff K ha0
  have hE1D : PowerSeries.X * PowerSeries.derivative ℚ E1 =
      E1 * (PowerSeries.C ((s * (p * M : ℕ) : ℤ) : ℚ) * Lderiv m) :=
    zpowS_logDeriv hc hDA _
  have hF1D : PowerSeries.X * PowerSeries.derivative ℚ F1 =
      F1 * (PowerSeries.C ((s * (p * M : ℕ) : ℤ) : ℚ) * Frob p (Lderiv m)) := by
    rw [Frob_logDeriv hp, zpowS_logDeriv hc hDA, Frob_eq hp, Frob_eq hp, map_mul, map_mul,
      PowerSeries.expand_C, ← Frob_eq hp, ← Frob_eq hp]
    have hCeq : PowerSeries.C (p : ℚ) * PowerSeries.C ((s * (M : ℕ) : ℤ) : ℚ) =
        PowerSeries.C ((s * (p * M : ℕ) : ℤ) : ℚ) := by
      rw [← map_mul]; congr 1; push_cast; ring
    calc PowerSeries.C (p : ℚ) * (F1 * (PowerSeries.C ((s * (M : ℕ) : ℤ) : ℚ) * Frob p (Lderiv m)))
        = F1 * ((PowerSeries.C (p : ℚ) * PowerSeries.C ((s * (M : ℕ) : ℤ) : ℚ)) * Frob p (Lderiv m)) := by ring
      _ = F1 * (PowerSeries.C ((s * (p * M : ℕ) : ℤ) : ℚ) * Frob p (Lderiv m)) := by rw [hCeq]
  have hXa : PowerSeries.X * PowerSeries.derivative ℚ a =
      PowerSeries.C ((s * (p * M : ℕ) : ℤ) : ℚ) * (PowerSeries.X * PowerSeries.derivative ℚ (Delta m p)) := by
    simp only [a, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, mul_zero, add_zero]
    ring
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hE1c, hF1c, hG1c, mul_one]
    · have hk1 : 1 ≤ k := by omega
      have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      have hcast_k : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast Nat.sub_add_cancel hk1
      have hLHS : PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative ℚ E1) =
          PowerSeries.coeff k E1 * (k : ℚ) := by
        rw [show k = (k - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          show k - 1 + 1 = k by omega, hcast_k]
      have hRHS_prod : PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative ℚ (F1 * G1)) =
          PowerSeries.coeff k (F1 * G1) * (k : ℚ) := by
        rw [show k = (k - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          show k - 1 + 1 = k by omega, hcast_k]
      have hFG_D : PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative ℚ (F1 * G1)) =
          PowerSeries.coeff k ((F1 * G1) * (PowerSeries.C ((s * (p * M : ℕ) : ℤ) : ℚ) * Lderiv m)) := by
        have hleib : PowerSeries.X * PowerSeries.derivative ℚ (F1 * G1) =
            (PowerSeries.X * PowerSeries.derivative ℚ F1) * G1 +
            F1 * (PowerSeries.X * PowerSeries.derivative ℚ G1) := by
          rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring
        rw [hleib, map_add, hF1D]
        have h2nd : PowerSeries.coeff k (F1 * (PowerSeries.X * PowerSeries.derivative ℚ G1)) =
            PowerSeries.coeff k (F1 * (G1 * (PowerSeries.X * PowerSeries.derivative ℚ a))) := by
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          rw [expTrunc_logDeriv_eq_up_to K ha0 x.2 (by omega)]
        rw [h2nd, ← map_add, hXa]
        congr 1
        have hsumD := Delta_logDeriv_add_Frob m p
        calc F1 * (PowerSeries.C ((s * (p * M : ℕ) : ℤ) : ℚ) * Frob p (Lderiv m)) * G1 +
              F1 * (G1 * (PowerSeries.C ((s * (p * M : ℕ) : ℤ) : ℚ) *
                (PowerSeries.X * PowerSeries.derivative ℚ (Delta m p))))
            = (F1 * G1) * (PowerSeries.C ((s * (p * M : ℕ) : ℤ) : ℚ) *
                (PowerSeries.X * PowerSeries.derivative ℚ (Delta m p) + Frob p (Lderiv m))) := by ring
          _ = (F1 * G1) * (PowerSeries.C ((s * (p * M : ℕ) : ℤ) : ℚ) * Lderiv m) := by rw [hsumD]
      apply mul_right_cancel₀ hk_ne
      rw [← hLHS, ← hRHS_prod, hE1D, hFG_D, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = 0
      · rw [hx2, PowerSeries.coeff_C_mul, Lderiv, PowerSeries.coeff_mk]; simp
      · rw [ih x.1 (by omega) (by omega)]

-- ============================================================
-- Step D: Carry inequalities for cL and p-adic bounds for EM and expTrunc
-- ============================================================

private lemma cL_sub_step {p L t j : ℕ} (hp : p.Prime) (_hj : 1 ≤ j) (hjt : j < t) :
    cL p L t ≤ cL p L j + ((L - 1) - padicValNat p (t - j)) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (t - j)
  set St := {i ∈ Finset.Ico 1 L | p ^ i ≤ 2 * (t % p ^ i)}
  set Sj := {i ∈ Finset.Ico 1 L | p ^ i ≤ 2 * (j % p ^ i)}
  have hsub : St ⊆ Sj ∪ Finset.Ico (v + 1) L := by
    intro i hi
    simp only [St, Sj, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    by_cases hiv : i ≤ v
    · left
      refine ⟨hi.1, ?_⟩
      have hdvd : p ^ i ∣ (t - j) := dvd_trans (pow_dvd_pow p hiv) pow_padicValNat_dvd
      rcases hdvd with ⟨q, hq⟩
      have hteq : t = p ^ i * q + j := by omega
      have hmod : t % p ^ i = j % p ^ i := by rw [hteq, Nat.mul_add_mod]
      rw [← hmod]; exact hi.2
    · right; omega
  calc cL p L t = St.card := rfl
    _ ≤ (Sj ∪ Finset.Ico (v + 1) L).card := Finset.card_le_card hsub
    _ ≤ Sj.card + (Finset.Ico (v + 1) L).card := Finset.card_union_le _ _
    _ = cL p L j + (L - (v + 1)) := by rw [Nat.card_Ico]; rfl
    _ = cL p L j + ((L - 1) - v) := by congr 1; omega

private lemma cL_le_sub_val {p L k : ℕ} (hp : p.Prime) :
    cL p L k ≤ (L - 1) - min (padicValNat p k) (L - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := min (padicValNat p k) (L - 1)
  have hsub : {i ∈ Finset.Ico 1 L | p ^ i ≤ 2 * (k % p ^ i)} ⊆ Finset.Ico (v + 1) L := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    refine ⟨?_, hi.1.2⟩
    by_contra hle
    have hiv : i ≤ padicValNat p k := by omega
    have hdvd : p ^ i ∣ k := dvd_trans (pow_dvd_pow p hiv) pow_padicValNat_dvd
    have h0 : k % p ^ i = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [h0, mul_zero] at hi
    have := pow_pos hp.pos i
    omega
  calc cL p L k ≤ (Finset.Ico (v + 1) L).card := Finset.card_le_card hsub
    _ = L - (v + 1) := Nat.card_Ico _ _
    _ = (L - 1) - v := by omega

private lemma cL_add_compl {p L a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    min (padicValNat p (a + b)) (L - 1) - min (padicValNat p a) (padicValNat p b) ≤
      cL p L a + cL p L b := by
  have : Fact p.Prime := ⟨hp⟩
  set v := min (padicValNat p (a + b)) (L - 1)
  set w := min (padicValNat p a) (padicValNat p b)
  set Sa := {i ∈ Finset.Ico 1 L | p ^ i ≤ 2 * (a % p ^ i)}
  set Sb := {i ∈ Finset.Ico 1 L | p ^ i ≤ 2 * (b % p ^ i)}
  have hsub : Finset.Ico (w + 1) (v + 1) ⊆ Sa ∪ Sb := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_union]
    have hi_L : i ∈ Finset.Ico 1 L := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hpi_ab : p ^ i ∣ (a + b) :=
      dvd_trans (pow_dvd_pow p (by omega : i ≤ padicValNat p (a + b))) pow_padicValNat_dvd
    have hpi_na : ¬ p ^ i ∣ a := by
      intro hd
      have hdb : p ^ i ∣ b := (Nat.dvd_add_right hd).mp hpi_ab
      have h1 := (padicValNat_dvd_iff_le (by omega : a ≠ 0)).mp hd
      have h2 := (padicValNat_dvd_iff_le (by omega : b ≠ 0)).mp hdb
      omega
    set x := a % p ^ i
    have hx_lt : x < p ^ i := Nat.mod_lt a (pow_pos hp.pos i)
    have hx_pos : 1 ≤ x := by
      by_contra h0
      have hx0 : a % p ^ i = 0 := by omega
      exact hpi_na (Nat.dvd_of_mod_eq_zero hx0)
    have hmod_b : b % p ^ i = p ^ i - x := by
      rcases hpi_ab with ⟨q, hq⟩
      have ha_eq : a = p ^ i * (a / p ^ i) + x := (Nat.div_add_mod a (p ^ i)).symm
      have hq_le : a / p ^ i + 1 ≤ q := by
        have hlt : p ^ i * (a / p ^ i) < p ^ i * q := by omega
        have := Nat.lt_of_mul_lt_mul_left hlt
        omega
      have hbeq : b = p ^ i * (q - (a / p ^ i + 1)) + (p ^ i - x) := by
        have hmul : p ^ i * (q - (a / p ^ i + 1)) + p ^ i * (a / p ^ i) + p ^ i = p ^ i * q := by
          rw [← mul_add, ← mul_add_one, add_assoc, Nat.sub_add_cancel hq_le]
        omega
      rw [hbeq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hpi_odd : Odd (p ^ i) := (hp.odd_of_ne_two hp2).pow
    rcases hpi_odd with ⟨t, ht⟩
    by_cases hx_ge : t + 1 ≤ x
    · left; simp only [Sa, Finset.mem_filter]; exact ⟨hi_L, by omega⟩
    · right; simp only [Sb, Finset.mem_filter]; exact ⟨hi_L, by rw [hmod_b]; omega⟩
  calc v - w = (Finset.Ico (w + 1) (v + 1)).card := by rw [Nat.card_Ico]; omega
    _ ≤ (Sa ∪ Sb).card := Finset.card_le_card hsub
    _ ≤ Sa.card + Sb.card := Finset.card_union_le Sa Sb

private lemma cL_p_mul {p r t : ℕ} (hp : p.Prime) :
    cL p (r + 1) (p * t) = cL p r t := by
  simp only [cL]
  refine Finset.card_bij (fun i _ => i - 1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    have hi2 : 2 ≤ i := by
      by_contra hlt
      have hi1 : i = 1 := by omega
      rw [hi1, pow_one, Nat.mul_mod_right, mul_zero] at hi
      have := hp.pos; omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hpow : p ^ i = p * p ^ (i - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hpow, Nat.mul_mod_mul_left] at hi
    have : p * p ^ (i - 1) ≤ p * (2 * (t % p ^ (i - 1))) := by linarith [hi.2]
    exact Nat.le_of_mul_le_mul_left this hp.pos
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    refine ⟨j + 1, ?_, Nat.add_sub_cancel j 1⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [pow_succ', Nat.mul_mod_mul_left]
    have := Nat.mul_le_mul_left p hj.2
    linarith

private lemma PDiv.div_nat_val {p a n : ℕ} {q : ℚ} (hp : p.Prime) (hn : n ≠ 0)
    (hva : padicValNat p n ≤ a) (h : PDiv p a q) : PDiv p (a - padicValNat p n) (q / (n : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p n
  set n' := n / p ^ v
  have hn_eq : n = p ^ v * n' := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hn'_nd : ¬ p ∣ n' := by
    intro hd
    have hd1 : p ^ (v + 1) ∣ n := by rw [pow_succ, hn_eq]; exact Nat.mul_dvd_mul_left (p ^ v) hd
    have := (padicValNat_dvd_iff_le hn).mp hd1
    omega
  rcases h with ⟨x, b, hb, rfl⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨x, b * n', hb.mul_left (coprime_of_not_dvd hp hn'_nd), ?_⟩
  rw [hn_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul]
  have hpow : (p : ℚ) ^ a = (p : ℚ) ^ v * (p : ℚ) ^ (a - v) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hpow]
  have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v hp0
  have hn'0 : (n' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h0; rw [h0, Nat.mul_zero] at hn_eq; exact hn hn_eq)
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb)
  field_simp [hpv0, hn'0, hb0]

private lemma EM_coeff_pdiv {m p r M : ℕ} {s : ℤ} {A : PowerSeries ℚ}
    (hm : 2 ≤ m) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) (hMd : p ^ (r - 1) ∣ M)
    (hc : PowerSeries.constantCoeff A = 1)
    (hD : PowerSeries.X * PowerSeries.derivative ℚ A =
      A * PowerSeries.mk (fun k => if k = 0 then 0 else OMA.S_oeis_a229452.c m k)) :
    ∀ t : ℕ, 1 ≤ t →
      PDiv p ((r - 1) - padicValNat p t + cL p r t)
        (PowerSeries.coeff t (OMA.S_oeis_a229452.zpowS A (s * (M : ℕ)))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hDA : PowerSeries.X * PowerSeries.derivative ℚ A = A * Lderiv m := by
    rw [hD]; congr 1; ext j
    simp only [Lderiv, PowerSeries.coeff_mk]
    by_cases hj : j = 0
    · simp [hj]
    · rw [if_neg hj, if_neg hj, cNat_cast_eq m j (by omega) (by omega)]
  set EM := OMA.S_oeis_a229452.zpowS A (s * (M : ℕ))
  have hEMD := zpowS_logDeriv hc hDA (s * (M : ℕ))
  have hint : ∀ k, PDiv p 0 (PowerSeries.coeff k EM) := fun k => by
    obtain ⟨z, hz⟩ := zpowS_coeff_int (by omega) hc hD (s * (M : ℕ)) k
    rw [hz]; exact PDiv.intCast p z
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht1
    by_cases hv : r - 1 ≤ padicValNat p t
    · have hcL0 : cL p r t = 0 := by
        have h := cL_le_sub_val (p := p) (L := r) (k := t) hp
        have : min (padicValNat p t) (r - 1) = r - 1 := min_eq_right hv
        omega
      rw [show (r - 1) - padicValNat p t + cL p r t = 0 by omega]
      exact hint t
    · have hcoeff := congrArg (PowerSeries.coeff t) hEMD
      have hcast_t : ((t - 1 : ℕ) : ℚ) + 1 = (t : ℚ) := by exact_mod_cast Nat.sub_add_cancel ht1
      rw [show t = (t - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        show t - 1 + 1 = t by omega, hcast_t, PowerSeries.coeff_mul] at hcoeff
      have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : PowerSeries.coeff t EM =
          (∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
            PowerSeries.coeff x.1 EM *
              PowerSeries.coeff x.2 (PowerSeries.C ((s * (M : ℕ) : ℤ) : ℚ) * Lderiv m)) / (t : ℚ) := by
        rw [eq_div_iff ht0]; exact hcoeff
      rw [heq]
      have hsum_pdiv : PDiv p ((r - 1) + cL p r t)
          (∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
            PowerSeries.coeff x.1 EM *
              PowerSeries.coeff x.2 (PowerSeries.C ((s * (M : ℕ) : ℤ) : ℚ) * Lderiv m)) := by
        apply PDiv.sum hp
        intro x hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [PowerSeries.coeff_C_mul, Lderiv, PowerSeries.coeff_mk]
        by_cases hx2 : x.2 = 0
        · rw [if_pos hx2, mul_zero, mul_zero]; exact PDiv.zero p _
        · rw [if_neg hx2]
          have hsM : PDiv p (r - 1) ((s * (M : ℕ) : ℤ) : ℚ) :=
            PDiv.intCast_pow_dvd (dvd_mul_of_dvd_right (by exact_mod_cast hMd) s)
          have hc2 : PDiv p (cL p r x.2) (cNat m x.2 : ℚ) := cNat_pdiv_cL hp hp5 hm (by omega)
          have hfac2 : PDiv p ((r - 1) + cL p r x.2) (((s * (M : ℕ) : ℤ) : ℚ) * (cNat m x.2 : ℚ)) :=
            hsM.mul hc2
          by_cases hx1 : x.1 = 0
          · have hx2t : x.2 = t := by omega
            rw [hx2t] at hfac2 ⊢
            exact (hint x.1).zero_mul hfac2
          · have hih := ih x.1 (by omega) (by omega)
            have hmul := hih.mul hfac2
            have hstep := cL_sub_step (p := p) (L := r) (t := t) (j := x.2) hp (by omega) (by omega)
            have hsub : t - x.2 = x.1 := by omega
            rw [hsub] at hstep
            exact hmul.mono (by omega)
      have hdiv := PDiv.div_nat_val hp (by omega : t ≠ 0) (by omega : padicValNat p t ≤ (r - 1) + cL p r t) hsum_pdiv
      exact hdiv.mono (by omega)

private lemma Delta_coeff_pdiv {m p r : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ k : ℕ, 1 ≤ k →
      PDiv p (2 * padicValNat p k + cL p (r + 1) k) (PowerSeries.coeff k (Delta m p)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro k hk1
  rw [Delta, PowerSeries.coeff_mk, if_neg (by omega)]
  by_cases hpk : p ∣ k
  · rw [if_pos hpk]
    set v := padicValNat p k
    have hv1 : 1 ≤ v := one_le_padicValNat_of_dvd (by omega) hpk
    set u := k / p
    have hk_eq : k = p * u := (Nat.mul_div_cancel' hpk).symm
    have hu1 : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) hpk) hp.pos
    have hu_dvd : p ^ (v - 1) ∣ u := by
      have h1 : p ^ v ∣ p * u := hk_eq ▸ pow_padicValNat_dvd
      rw [show p ^ v = p * p ^ (v - 1) by rw [← pow_succ', Nat.sub_add_cancel hv1]] at h1
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
    have hnum : PDiv p (3 * v + cL p r u) ((cNat m k : ℚ) - (cNat m u : ℚ)) := by
      rw [hk_eq]
      exact cNat_sub_pdiv hp hp5 hm hv1 hu1 hu_dvd
    have hdiv := PDiv.div_nat_val hp (by omega : k ≠ 0) (by omega : v ≤ 3 * v + cL p r u) hnum
    have hcL_eq : cL p (r + 1) k = cL p r u := by rw [hk_eq]; exact cL_p_mul hp
    rw [hcL_eq]
    exact hdiv.mono (by omega)
  · rw [if_neg hpk]
    have hv0 : padicValNat p k = 0 := padicValNat.eq_zero_of_not_dvd hpk
    rw [hv0, mul_zero, zero_add]
    exact (cNat_pdiv_cL hp hp5 hm hk1).div_nat_coprime (coprime_of_not_dvd hp hpk)

private lemma Delta_pow_coeff_pdiv_zero {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ d k : ℕ, PDiv p 0 (PowerSeries.coeff k (Delta m p ^ d)) := by
  intro d
  induction d with
  | zero =>
    intro k
    cases k with
    | zero => simpa using PDiv.intCast p 1
    | succ k => simpa using PDiv.zero p 0
  | succ d ih =>
    intro k
    rw [pow_succ, PowerSeries.coeff_mul]
    apply PDiv.sum hp
    intro x _
    by_cases hx2 : x.2 = 0
    · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, Delta_constantCoeff, mul_zero]
      exact PDiv.zero p 0
    · have h2 := (Delta_coeff_pdiv (r := 0) hm hp hp5 x.2 (by omega)).mono (Nat.zero_le _)
      exact (ih x.1).zero_mul h2

private lemma expTrunc_term_ge3_pdiv {m p r d k : ℕ} {c : ℤ}
    (hm : 2 ≤ m) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (hc : ((p : ℤ) ^ r) ∣ c) (hd : 3 ≤ d) :
    PDiv p (3 * r)
      (PowerSeries.coeff k (PowerSeries.C ((d.factorial : ℚ)⁻¹) * (PowerSeries.C (c : ℚ) * Delta m p) ^ d)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  have hDelta0 := Delta_pow_coeff_pdiv_zero hm hp hp5 d k
  have hcd : PDiv p (d * r) ((c : ℚ) ^ d) := by
    have h1 : PDiv p r (c : ℚ) := PDiv.intCast_pow_dvd hc
    simpa [mul_comm] using h1.pow d
  have hfac_val : padicValNat p d.factorial ≤ d * r - 3 * r := by
    by_cases hd3 : d = 3
    · subst hd3
      have h6 : ¬ p ∣ 6 := by
        intro hd
        rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hd) with h2 | h3
        · exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)
        · exact absurd (Nat.le_of_dvd (by decide) h3) (by omega)
      have h0 : padicValNat p (Nat.factorial 3) = 0 :=
        padicValNat.eq_zero_of_not_dvd (by change ¬ p ∣ 6; exact h6)
      omega
    · have hd4 : 4 ≤ d := by omega
      have hleg := sub_one_mul_padicValNat_factorial (p := p) d
      have hle : (p - 1) * padicValNat p d.factorial ≤ d := by omega
      have h4le : 4 * padicValNat p d.factorial ≤ d := le_trans (Nat.mul_le_mul_right _ (by omega)) hle
      have hmul : 4 * (d * r - 3 * r) = 4 * ((d - 3) * r) := by
        rw [Nat.sub_mul]
      have : d ≤ 4 * (d - 3) := by omega
      have : 4 * (d - 3) ≤ 4 * ((d - 3) * r) := by nlinarith
      omega
  have hrew : (d.factorial : ℚ)⁻¹ * ((c : ℚ) ^ d * PowerSeries.coeff k (Delta m p ^ d)) =
      ((c : ℚ) ^ d / (d.factorial : ℚ)) * PowerSeries.coeff k (Delta m p ^ d) := by ring
  rw [hrew]
  have h3r : 3 * r ≤ d * r := Nat.mul_le_mul_right r hd
  have hdiv := PDiv.div_nat_val hp (Nat.factorial_ne_zero d) (by omega : padicValNat p d.factorial ≤ d * r) hcd
  exact (hdiv.mul_zero hDelta0).mono (by omega)

private lemma expTrunc_coeff_pdiv {m p r K t : ℕ} {c : ℤ}
    (hm : 2 ≤ m) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (hc : ((p : ℤ) ^ r) ∣ c) (ht1 : 1 ≤ t) :
    PDiv p (r + 2 * min (padicValNat p (p * t)) r + cL p r t)
      (PowerSeries.coeff (p * t) (expTrunc K (PowerSeries.C (c : ℚ) * Delta m p))) := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [expTrunc, map_sum]
  apply PDiv.sum hp
  intro d _
  have htarget_le : r + 2 * min (padicValNat p (p * t)) r + cL p r t ≤ 3 * r := by
    have h1 := cL_le_sub_val (p := p) (L := r + 1) (k := p * t) hp
    rw [cL_p_mul hp, Nat.add_sub_cancel] at h1
    omega
  match d with
  | 0 =>
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, map_one, PowerSeries.coeff_one]
    rw [if_neg (by have := hp.pos; nlinarith)]
    exact PDiv.zero p _
  | 1 =>
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_mul, PowerSeries.coeff_C_mul]
    have hc1 : PDiv p r (c : ℚ) := PDiv.intCast_pow_dvd hc
    have hD1 := Delta_coeff_pdiv (r := r) hm hp hp5 (p * t) (by nlinarith [hp.pos])
    rw [cL_p_mul hp] at hD1
    exact (hc1.mul hD1).mono (by omega)
  | 2 =>
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      pow_two (Delta m p), PowerSeries.coeff_mul]
    have hc2 : PDiv p (2 * r) ((c : ℚ) ^ 2) := by
      have h1 : PDiv p r (c : ℚ) := PDiv.intCast_pow_dvd hc
      simpa [two_mul] using h1.pow 2
    have hD2 : PDiv p (min (padicValNat p (p * t)) r)
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (p * t),
          PowerSeries.coeff x.1 (Delta m p) * PowerSeries.coeff x.2 (Delta m p)) := by
      apply PDiv.sum hp
      intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hx1 : x.1 = 0
      · rw [hx1, PowerSeries.coeff_zero_eq_constantCoeff, Delta_constantCoeff, zero_mul]
        exact PDiv.zero p _
      by_cases hx2 : x.2 = 0
      · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, Delta_constantCoeff, mul_zero]
        exact PDiv.zero p _
      have h1 := Delta_coeff_pdiv (r := r) hm hp hp5 x.1 (by omega)
      have h2 := Delta_coeff_pdiv (r := r) hm hp hp5 x.2 (by omega)
      have hmul := h1.mul h2
      have hcompl := cL_add_compl (p := p) (L := r + 1) (a := x.1) (b := x.2) hp (by omega) (by omega) (by omega)
      rw [hx, Nat.add_sub_cancel] at hcompl
      have hmin_le : min (padicValNat p x.1) (padicValNat p x.2) ≤ padicValNat p x.1 := min_le_left _ _
      have hmin_le2 : min (padicValNat p x.1) (padicValNat p x.2) ≤ padicValNat p x.2 := min_le_right _ _
      exact hmul.mono (by omega)
    have hrew : ((Nat.factorial 2 : ℕ) : ℚ)⁻¹ * ((c : ℚ) ^ 2 *
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (p * t),
            PowerSeries.coeff x.1 (Delta m p) * PowerSeries.coeff x.2 (Delta m p)) =
        (((c : ℚ) ^ 2 * ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (p * t),
            PowerSeries.coeff x.1 (Delta m p) * PowerSeries.coeff x.2 (Delta m p)) / (2 : ℕ)) := by
      norm_num; ring
    rw [hrew]
    have hprod := (hc2.mul hD2).div_nat_coprime (coprime_two_of_ge_five hp hp5)
    have hcL_bound := cL_le_sub_val (p := p) (L := r + 1) (k := p * t) hp
    rw [cL_p_mul hp, Nat.add_sub_cancel] at hcL_bound
    exact hprod.mono (by omega)
  | d + 3 =>
    exact (expTrunc_term_ge3_pdiv hm hp hp5 hr hc (by omega)).mono htarget_le

-- ============================================================
-- Step E: Main theorem for all m >= 2, all r_mul >= 1, all s : ℤ (and m = 1)
-- ============================================================

private lemma bb_supercong_ge2 {m r_mul p n k : ℕ} {s : ℤ} {A : PowerSeries ℚ}
    (hm : 2 ≤ m) (_hr_mul : 1 ≤ r_mul) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hc : PowerSeries.constantCoeff A = 1)
    (hD : PowerSeries.X * PowerSeries.derivative ℚ A =
      A * PowerSeries.mk (fun j => if j = 0 then 0 else OMA.S_oeis_a229452.c m j)) :
    OMA.S_oeis_a229452.Cong
      (OMA.S_oeis_a229452.bb A r_mul s (n * p ^ k))
      (OMA.S_oeis_a229452.bb A r_mul s (n * p ^ (k - 1)))
      (p ^ (3 * k)) := by
  have : Fact p.Prime := ⟨hp⟩
  set M := n * p ^ (k - 1)
  set N := n * p ^ k
  have hNpM : N = p * M := by
    simp only [N, M, mul_comm p, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  have hMk : p ^ (k - 1) ∣ M := dvd_mul_left _ _
  have hNk : p ^ k ∣ N := dvd_mul_left _ _
  obtain ⟨zN, hzN⟩ := zpowS_coeff_int (by omega) hc hD (s * N) (r_mul * N)
  obtain ⟨zM, hzM⟩ := zpowS_coeff_int (by omega) hc hD (s * M) (r_mul * M)
  have hdvd : ((p : ℤ) ^ (3 * k)) ∣ (zN - zM) := by
    apply PDiv.int_dvd_of_pdiv hp
    rw [Int.cast_sub, ← hzN, ← hzM]
    set X_M := r_mul * M
    have hX_M_dvd : p ^ (k - 1) ∣ X_M := dvd_mul_of_dvd_right hMk r_mul
    have hX_N : r_mul * N = p * X_M := by rw [hNpM]; ring
    set G := expTrunc (p * X_M) (PowerSeries.C ((s * (p * M : ℕ) : ℤ) : ℚ) * Delta m p)
    have hsplit := dwork_split_agree (by omega) hp hc hD s M (p * X_M) (p * X_M) le_rfl
    have hEM_eq : OMA.S_oeis_a229452.zpowS A (s * (N : ℕ)) =
        OMA.S_oeis_a229452.zpowS A (s * (p * M : ℕ)) := by rw [hNpM]
    rw [hX_N, hEM_eq, hsplit, PowerSeries.coeff_mul]
    set EM := OMA.S_oeis_a229452.zpowS A (s * (M : ℕ))
    have hfilt : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (p * X_M),
          PowerSeries.coeff x.1 (Frob p EM) * PowerSeries.coeff x.2 G) =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (p * X_M)).filter (fun x => p ∣ x.1),
          PowerSeries.coeff x.1 (Frob p EM) * PowerSeries.coeff x.2 G := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Frob, PowerSeries.coeff_mk]
      split_ifs <;> simp
    rw [hfilt]
    have hbij : (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (p * X_M)).filter (fun x => p ∣ x.1),
          PowerSeries.coeff x.1 (Frob p EM) * PowerSeries.coeff x.2 G) =
        ∑ t ∈ Finset.range (X_M + 1),
          PowerSeries.coeff (X_M - t) EM * PowerSeries.coeff (p * t) G := by
      refine Finset.sum_bij (fun x _ => x.2 / p) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [Finset.mem_range]
        have hx2 : p ∣ x.2 := (Nat.dvd_add_right hx.2).mp (hx.1.symm ▸ dvd_mul_right p X_M)
        rcases hx2 with ⟨t, ht⟩
        rw [ht, Nat.mul_div_cancel_left t hp.pos]
        have : p * t ≤ p * X_M := by omega
        have := Nat.le_of_mul_le_mul_left this hp.pos
        omega
      · intro x hx y hy hxy
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
        have hx2 : p ∣ x.2 := (Nat.dvd_add_right hx.2).mp (hx.1.symm ▸ dvd_mul_right p X_M)
        have hy2 : p ∣ y.2 := (Nat.dvd_add_right hy.2).mp (hy.1.symm ▸ dvd_mul_right p X_M)
        have h2 : x.2 = y.2 := by rw [← Nat.mul_div_cancel' hx2, ← Nat.mul_div_cancel' hy2, hxy]
        exact Prod.ext (by omega) h2
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨(p * (X_M - t), p * t), ?_, Nat.mul_div_cancel_left t hp.pos⟩
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by rw [← mul_add, Nat.sub_add_cancel (by omega)], dvd_mul_right p _⟩
      · intro x hx
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hx2 : p ∣ x.2 := (Nat.dvd_add_right hx.2).mp (hx.1.symm ▸ dvd_mul_right p X_M)
        rcases hx2 with ⟨t, ht⟩
        have hx1 : x.1 = p * (X_M - t) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hx1, ht, Nat.mul_div_cancel_left t hp.pos]
        simp only [Frob, PowerSeries.coeff_mk, if_pos (dvd_mul_right p _),
          Nat.mul_div_cancel_left _ hp.pos]
    rw [hbij, Finset.sum_range_succ']
    have hG0 : PowerSeries.coeff 0 G = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact expTrunc_constantCoeff _ (by simp [Delta_constantCoeff])
    simp only [Nat.sub_zero, mul_zero, hG0, mul_one, add_sub_cancel_right]
    apply PDiv.sum hp
    intro t0 ht0
    rw [Finset.mem_range] at ht0
    set t := t0 + 1
    have ht1 : 1 ≤ t := by omega
    have htle : t ≤ X_M := by omega
    have hc_dvd : ((p : ℤ) ^ k) ∣ (s * (p * M : ℕ) : ℤ) := by
      rw [← hNpM]; exact dvd_mul_of_dvd_right (by exact_mod_cast hNk) s
    have hG_pdiv := expTrunc_coeff_pdiv (K := p * X_M) hm hp hp5 hk hc_dvd ht1
    set e := padicValNat p t
    have hv_pt : padicValNat p (p * t) = e + 1 := by
      rw [padicValNat.mul hp.ne_zero (by omega), padicValNat.self hp.one_lt, add_comm]
    rw [hv_pt] at hG_pdiv
    by_cases he : k - 1 ≤ e
    · have hEM0 : PDiv p 0 (PowerSeries.coeff (X_M - t) EM) := by
        obtain ⟨z, hz⟩ := zpowS_coeff_int (by omega) hc hD (s * M) (X_M - t)
        rw [hz]; exact PDiv.intCast p z
      exact (hEM0.zero_mul hG_pdiv).mono (by omega)
    · have ht_lt : t < X_M := by
        by_contra hge
        have hteq : t = X_M := by omega
        have := (padicValNat_dvd_iff_le (by omega : t ≠ 0)).mp (hteq ▸ hX_M_dvd)
        omega
      have hEM_pdiv := EM_coeff_pdiv (s := s) hm hp hp5 hk hMk hc hD (X_M - t) (by omega)
      have hv_sub : padicValNat p (X_M - t) = e := by
        have hpe_X : p ^ e ∣ X_M := dvd_trans (pow_dvd_pow p (by omega : e ≤ k - 1)) hX_M_dvd
        have hpe_t : p ^ e ∣ t := pow_padicValNat_dvd
        have hpe_sub : p ^ e ∣ (X_M - t) := Nat.dvd_sub hpe_X hpe_t
        have hge : e ≤ padicValNat p (X_M - t) := (padicValNat_dvd_iff_le (by omega)).mp hpe_sub
        have hle : padicValNat p (X_M - t) ≤ e := by
          by_contra hgt
          have h1 : p ^ (e + 1) ∣ (X_M - t) :=
            dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd
          have h2 : p ^ (e + 1) ∣ X_M := dvd_trans (pow_dvd_pow p (by omega)) hX_M_dvd
          have h3 : p ^ (e + 1) ∣ t := by
            have hadd : (X_M - t) + t = X_M := Nat.sub_add_cancel (by omega)
            exact (Nat.dvd_add_right h1).mp (hadd.symm ▸ h2)
          have := (padicValNat_dvd_iff_le (by omega : t ≠ 0)).mp h3
          omega
        omega
      have hcompl := cL_add_compl (p := p) (L := k) (a := X_M - t) (b := t) hp (by omega) (by omega) ht1
      rw [Nat.sub_add_cancel htle, hv_sub, min_self] at hcompl
      have hv_XM : k - 1 ≤ padicValNat p X_M :=
        (padicValNat_dvd_iff_le (by
          have hM1 : 1 ≤ M := Nat.mul_pos hn (pow_pos hp.pos _)
          nlinarith)).mp hX_M_dvd
      have hmin_XM : min (padicValNat p X_M) (k - 1) = k - 1 := min_eq_right hv_XM
      rw [hmin_XM] at hcompl
      have hmul := hEM_pdiv.mul hG_pdiv
      rw [hv_sub] at hmul
      exact hmul.mono (by omega)
  rcases hdvd with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  simp only [OMA.S_oeis_a229452.bb]
  rw [hzN, hzM, ← Int.cast_sub, hz]
  push_cast; rfl

private lemma bb_supercong_m1 {p n k : ℕ} {A : PowerSeries ℚ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hc : PowerSeries.constantCoeff A = 1)
    (hD : PowerSeries.X * PowerSeries.derivative ℚ A =
      A * PowerSeries.mk (fun j => if j = 0 then 0 else OMA.S_oeis_a229452.c 1 j)) :
    OMA.S_oeis_a229452.Cong
      (OMA.S_oeis_a229452.bb A 1 1 (n * p ^ k))
      (OMA.S_oeis_a229452.bb A 1 1 (n * p ^ (k - 1)))
      (p ^ (3 * k)) := by
  have hA_eq : A = negBinomSeries 1 1 := by
    ext j
    refine logDeriv_unique_up_to j hc (negBinomSeries_constantCoeff 1 1) hD
      (negBinomSeries_logDeriv 1 1 le_rfl) ?_ ?_ j le_rfl
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; simp
    · intro t _
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      by_cases ht0 : t = 0
      · simp [ht0]
      · rw [if_neg ht0, if_pos ⟨by omega, one_dvd t⟩, ← cNat_cast_eq 1 t le_rfl (by omega), cNat_one]
        simp
  have hA1 : negBinomSeries 1 1 = PowerSeries.mk 1 := by ext; simp [negBinomSeries, Ring.choose_natCast]
  have hbb_eq : ∀ q : ℕ, 1 ≤ q →
      OMA.S_oeis_a229452.bb A 1 1 q = (((2 * q - 1).choose (q - 1) : ℕ) : ℚ) := by
    intro q hq
    obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
    simp only [OMA.S_oeis_a229452.bb, OMA.S_oeis_a229452.zpowS, one_mul, Nat.cast_nonneg, ↓reduceIte,
      Int.toNat_natCast, hA_eq, hA1, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]
    rw [show 2 * (d + 1) - 1 = d + (d + 1) by omega, Nat.add_sub_cancel]
  set M := n * p ^ (k - 1)
  set N := n * p ^ k
  have hM1 : 1 ≤ M := Nat.mul_pos hn (pow_pos hp.pos _)
  have hN1 : 1 ≤ N := Nat.mul_pos hn (pow_pos hp.pos _)
  have hNpM : N = p * M := by
    simp only [N, M, mul_comm p, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  have hdvd : ((p : ℤ) ^ (3 * k)) ∣ (((2 * N - 1).choose (N - 1) : ℤ) - ((2 * M - 1).choose (M - 1) : ℤ)) := by
    apply PDiv.int_dvd_of_pdiv hp
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have hhalf : ∀ q : ℕ, 1 ≤ q → (((2 * q - 1).choose (q - 1) : ℕ) : ℚ) = (((2 * q).choose q : ℕ) : ℚ) / 2 := by
      intro q hq
      have h1 : (2 * q) * (2 * q - 1).choose (q - 1) = q * (2 * q).choose q := by
        have h := Nat.add_one_mul_choose_eq (2 * q - 1) (q - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * q), Nat.sub_add_cancel hq] at h
        linarith
      have h1q : (2 : ℚ) * (q : ℚ) * (((2 * q - 1).choose (q - 1) : ℕ) : ℚ) =
          (q : ℚ) * (((2 * q).choose q : ℕ) : ℚ) := by
        have := congrArg (Nat.cast (R := ℚ)) h1
        simpa [Nat.cast_mul, mul_assoc] using this
      have hq0 : (q : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hq0
      linarith
    rw [hhalf N hN1, hhalf M hM1, hNpM, show 2 * (p * M) = p * (2 * M) by ring]
    have hkaz := kazandzidis_choose_pdiv (p := p) (a := 2 * M) (b := M) (x := k - 1) (y := k - 1)
      hp hp5 (by omega) le_rfl (dvd_mul_of_dvd_right (dvd_mul_left _ _) 2) (dvd_mul_left _ _)
      (Or.inr (Or.inl (dvd_mul_left _ _)))
    rw [show 2 * (k - 1) + (k - 1) + 3 = 3 * k by omega] at hkaz
    have hne : (((2 * M).choose M : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hrew : (((p * (2 * M)).choose (p * M) : ℕ) : ℚ) / 2 - (((2 * M).choose M : ℕ) : ℚ) / 2 =
        ((((2 * M).choose M : ℕ) : ℚ) * ((((p * (2 * M)).choose (p * M) : ℕ) : ℚ) /
          (((2 * M).choose M : ℕ) : ℚ) - 1)) / (2 : ℕ) := by
      push_cast; field_simp [hne]
    rw [hrew]
    exact ((PDiv.natCast p ((2 * M).choose M)).zero_mul hkaz).div_nat_coprime (coprime_two_of_ge_five hp hp5)
  rcases hdvd with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [hbb_eq N hN1, hbb_eq M hM1]
  have hq : (((2 * N - 1).choose (N - 1) : ℤ) : ℚ) - (((2 * M - 1).choose (M - 1) : ℤ) : ℚ) =
      (((p ^ (3 * k) : ℕ) : ℚ)) * (z : ℚ) := by
    rw [← Int.cast_sub, hz]; push_cast; rfl
  simpa using hq

end OMA_A229452

theorem OMA.solution : type_of% @OMA.S_oeis_a229452.main := by
  intro m hm A hc hD
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    exact OMA_A229452.zpowS_coeff_int hm hc hD (1 * (n : ℕ)) (1 * n)
  · intro p hp hp5 n k hn hk
    by_cases hm1 : m = 1
    · subst hm1
      exact OMA_A229452.bb_supercong_m1 hp hp5 hn hk hc hD
    · exact OMA_A229452.bb_supercong_ge2 (by omega) le_rfl hp hp5 hn hk hc hD
  · intro hm3 r hr s p hp hp5 n k hn hk
    subst hm3
    exact OMA_A229452.bb_supercong_ge2 (by omega) hr hp hp5 hn hk hc hD
