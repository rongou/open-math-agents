import OMAStatements.S_oeis_a333563
import Mathlib

/-!
# Proof of OEIS A333563 (all three Bala supercongruences mod p^(3k))

-- Credit: Daniel Whorlow (@draonbioetl)

We prove all three conjectured supercongruences for OEIS A333563:
for every prime `p >= 5` and integers `n, k >= 1`,
1. `a (n * p ^ k) == a (n * p ^ (k - 1)) [ZMOD p ^ (3 * k)]`,
2. `r (n * p ^ k) - r (n * p ^ (k - 1)) = p ^ (3 * k) * z` for some `z : ℤ`,
3. `u (n * p ^ k) - u (n * p ^ (k - 1)) = p ^ (3 * k) * z` for some `z : ℤ`.

Proof overview:
1. Using the Catalan generating-function identity `C = 1 + X * C ^ 2` and Pascal's rule,
   we show `coeff k (C ^ n) = B n k` where `B n k = C(n + 2k - 1, k) - C(n + 2k - 1, k - 1)
   = (n / (n + 2k)) * C(n + 2k, k)` is an integer, giving a unified integer-sum formula for
   `a n`, `r n`, and `u n`.
2. By Kummer's theorem (`padicValNat_choose`), complementary carries give
   `p ^ (r - 1 - e) ∣ C(M + 2j - 1, j - 1) * C(5M - 2j - 1, 2M - j - 1)` whenever
   `p ^ (r - 1) ∣ M` and `e = padicValNat p j < r - 1`.
3. Combining this with Kazandzidis's congruence (`qpk`), every
   non-multiple-of-`p` summand is individually divisible by `p ^ (3 * k)`, and every
   multiple-of-`p` summand difference `T(p*M, p*j) - T(M, j)` is individually divisible
   by `p ^ (3 * k)`.
-/

open scoped BigOperators
open Finset PowerSeries

namespace OMA_A333563

-- ============================================================
-- Step 1: p-divisibility in ℚ and finite product expansions
-- ============================================================

private def PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Nat.Coprime b p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

private lemma qdc (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, Nat.coprime_one_left p, by simp⟩

private lemma qlp (p : ℕ) (a : ℤ) : PDiv p 0 (a : ℚ) :=
  ⟨a, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.pow_p (p k : ℕ) : PDiv p k ((p : ℚ) ^ k) :=
  ⟨1, 1, Nat.coprime_one_left p, by simp⟩

private lemma qye {p : ℕ} {q : ℚ} (a : ℤ) (h : q = (a : ℚ)) : PDiv p 0 q :=
  h ▸ qlp p a

private lemma qcj {p k : ℕ} {n : ℤ} (hd : ((p : ℤ) ^ k) ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨m, 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma qyk {p k n : ℕ} (hd : p ^ k ∣ n) : PDiv p k (n : ℚ) := by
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
  | 0 => by simpa using qlp p 1
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (h.pow n).mul h

private lemma PDiv.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p k (f i)) : PDiv p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact qdc p k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma PDiv.prod_zero {ι : Type*} {p : ℕ} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p 0 (f i)) : PDiv p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using qlp p 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_zero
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

private lemma PDiv.prod_sub_prod {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι)
    (f g : ι → ℚ) (hf : ∀ i ∈ s, PDiv p 0 (f i)) (hg : ∀ i ∈ s, PDiv p 0 (g i))
    (hfg : ∀ i ∈ s, PDiv p k (f i - g i)) :
    PDiv p k ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact qdc p k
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

private lemma qol {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := by
  have h1 : ∀ i ∈ s, PDiv p 0 (1 + f i) := fun i hi =>
    (qlp p 1).add hp ((hf i hi).mono (Nat.zero_le k))
  have h2 : ∀ i ∈ s, PDiv p 0 (1 : ℚ) := fun _ _ => qlp p 1
  have h3 : ∀ i ∈ s, PDiv p k ((1 + f i) - 1) := fun i hi => by simpa using hf i hi
  simpa using PDiv.prod_sub_prod hp s (fun i => 1 + f i) (fun _ => 1) h1 h2 h3

private lemma qyb {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (2 * k) ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact qdc p (2 * k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : PDiv p k (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hprod_sub : PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := qol hp s f hfs
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) + f a * ((∏ i ∈ s, (1 + f i)) - 1) := by ring
    rw [hrew]
    have hmul : PDiv p (2 * k) (f a * ((∏ i ∈ s, (1 + f i)) - 1)) := by
      simpa [two_mul] using hfa.mul hprod_sub
    exact hih.add hp hmul

private lemma qjk {ι : Type*} {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (3 * k) ((∏ i ∈ s, (1 + f i)) - 1 - (∑ i ∈ s, f i) -
      ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, (f i) ^ 2) / 2) := by
  classical
  have _ := hp3
  induction s using Finset.induction_on with
  | empty => simp; exact qdc p (3 * k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : PDiv p k (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hlin := qyb hp s f hfs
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

private lemma qdj {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) : Nat.Coprime n p :=
  (hp.coprime_iff_not_dvd.mpr h).symm

private lemma qhc {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 2 p :=
  qdj hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)

private lemma qmn {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 3 p :=
  qdj hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)

-- ============================================================
-- Step 2: Coprime index sets, bijections, and power-sum congruences
-- ============================================================

private def USet (p m e : ℕ) : Finset ℕ :=
  (Finset.range (m * p ^ e)).filter (fun t => ¬ p ∣ t)

private lemma ql {p m e t : ℕ} : t ∈ USet p m e ↔ t < m * p ^ e ∧ ¬ p ∣ t := by
  simp [USet]

private lemma qdk {p m e t : ℕ} (ht : t ∈ USet p m e) : 1 ≤ t := by
  have h := (ql.mp ht).2
  by_contra h0
  have ht0 : t = 0 := by omega
  subst ht0
  exact h (dvd_zero p)

private lemma qgi {p : ℕ} (_hp : p.Prime) :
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

private lemma qhm {R : Type*} [AddCommMonoid R] (p m e : ℕ) (he : 1 ≤ e)
    (f : ℕ → R) :
    (∑ t ∈ USet p m e, f t) =
      ∑ q ∈ Finset.range m, ∑ s ∈ USet p 1 e, f (q * p ^ e + s) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun t _ => (t / p ^ e, t % p ^ e)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [ql] at ht
    rw [Finset.mem_product, Finset.mem_range, ql, one_mul]
    have hpe : 0 < p ^ e := by
      by_contra h0
      have : p ^ e = 0 := by omega
      rw [this, mul_zero] at ht
      omega
    refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht.1), Nat.mod_lt t hpe, ?_⟩
    intro hd
    have qj : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hdiv : t = p ^ e * (t / p ^ e) + t % p ^ e := (Nat.div_add_mod t (p ^ e)).symm
    exact ht.2 (by rw [hdiv]; exact dvd_add (dvd_mul_of_dvd_left qj _) hd)
  · intro a _ b _ hab
    have h1 : a / p ^ e = b / p ^ e := congrArg Prod.fst hab
    have h2 : a % p ^ e = b % p ^ e := congrArg Prod.snd hab
    rw [← Nat.div_add_mod a (p ^ e), ← Nat.div_add_mod b (p ^ e), h1, h2]
  · intro ⟨q, s⟩ hqs
    rw [Finset.mem_product, Finset.mem_range, ql, one_mul] at hqs
    refine ⟨q * p ^ e + s, ?_, ?_⟩
    · rw [ql]
      refine ⟨?_, ?_⟩
      · calc q * p ^ e + s < q * p ^ e + p ^ e := by omega
          _ = (q + 1) * p ^ e := by ring
          _ ≤ m * p ^ e := Nat.mul_le_mul_right _ (by omega)
      · intro hd
        have qj : p ∣ p ^ e := dvd_pow_self p (by omega)
        have hmul : p ∣ q * p ^ e := dvd_mul_of_dvd_right qj q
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

private lemma qzn {p m e d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hd : Odd d) :
    PDiv p e (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) := by
  have hpair : (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) =
      ∑ t ∈ USet p m e, (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d := by
    refine Finset.sum_bij (fun t _ => m * p ^ e - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [ql] at ht ⊢
      have qj : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨by have := qdk (ql.mpr ht); omega, fun hsub => ht.2 ?_⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ qj)
    · intro a ha b hb hab
      rw [ql] at ha hb
      omega
    · intro t ht
      rw [ql] at ht
      have ht1 := qdk (ql.mpr ht)
      have qj : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨m * p ^ e - t, ql.mpr ⟨by omega, fun hsub => ht.2 ?_⟩, by omega⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ qj)
    · intro t ht
      rw [ql] at ht
      have hsub : m * p ^ e - (m * p ^ e - t) = t := Nat.sub_sub_self (by omega)
      rw [hsub]
  have h2 : (2 : ℚ) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) =
      ∑ t ∈ USet p m e, (((t : ℚ)⁻¹) ^ d + (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d) := by
    rw [two_mul, Finset.sum_add_distrib]
    congr 1
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (qhc hp hp5)
  rw [Nat.cast_ofNat, h2]
  apply PDiv.sum hp
  intro t ht
  have htm := ql.mp ht
  have hcop_t : Nat.Coprime t p := qdj hp htm.2
  have qj : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
  have hnd_sub : ¬ p ∣ (m * p ^ e - t) := by
    intro hsub
    have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
    exact htm.2 ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ qj))
  have hcop_sub : Nat.Coprime (m * p ^ e - t) p := qdj hp hnd_sub
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := qdk ht; omega)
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
    have := qcj hpe_dvd_z
    simpa using this
  exact hnum.div_nat_coprime ((hcop_t.pow_left d).mul_left (hcop_sub.pow_left d))

private lemma qxo {p e d : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)]
    (hz : (∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d)) = 0) :
    PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ d) := by
  let S := USet p 1 e
  let D : ℕ := ∏ s ∈ S, s ^ d
  have hcop_s : ∀ s ∈ S, Nat.Coprime s p := fun s hs => qdj hp (ql.mp hs).2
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
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := qdk hs; omega)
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
        have ha_lt : a < p ^ e := by simpa [S, USet] using (ql.mp ha).1
        have hb_lt : b < p ^ e := by simpa [S, USet] using (ql.mp hb).1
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
        refine ⟨s, ql.mpr ⟨by simpa using hs_lt, hs_nd⟩, ?_⟩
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
  exact (qyk hdvd).div_nat_coprime hcop_D

private lemma qdx {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2) := by
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  apply qxo hp he
  have hcop2 : Nat.Coprime 2 (p ^ e) := (qhc hp hp5).pow_right e
  have hcop3 : Nat.Coprime 3 (p ^ e) := (qmn hp hp5).pow_right e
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

private lemma qxi {p m e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    PDiv p (2 * e) ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e) := by
  rw [qhm p m e he]
  have hm : (m : ℚ) * S2 p e = ∑ q ∈ Finset.range m, S2 p e := by simp
  rw [hm, ← Finset.sum_sub_distrib]
  apply PDiv.sum hp
  intro q _
  simp only [S2]
  have hodd : PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) :=
    qzn hp hp5 he ⟨1, by norm_num⟩
  have hlin : PDiv p (2 * e) (2 * (q : ℚ) * (p : ℚ) ^ e * ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) := by
    have h2q : PDiv p 0 (2 * (q : ℚ)) := qye (2 * (q : ℤ)) (by push_cast; ring)
    have h1 : PDiv p e (2 * (q : ℚ) * (p : ℚ) ^ e) := h2q.zero_mul (PDiv.pow_p p e)
    simpa [two_mul] using h1.mul hodd
  have hrem : PDiv p (2 * e)
      (((∑ s ∈ USet p 1 e, (((q * p ^ e + s : ℕ) : ℚ)⁻¹) ^ 2) -
        ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2) +
        2 * (q : ℚ) * (p : ℚ) ^ e * ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro s hs
    have hsm := ql.mp hs
    have hcs : Nat.Coprime s p := qdj hp hsm.2
    have hnd_qs : ¬ p ∣ (q * p ^ e + s) := by
      intro hd
      have hpe : p ∣ q * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q
      exact hsm.2 ((Nat.dvd_add_right hpe).mp hd)
    have hcqs : Nat.Coprime (q * p ^ e + s) p := qdj hp hnd_qs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := qdk hs; omega)
    have hqs0 : ((q * p ^ e + s : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := qdk hs; omega)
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
      qye ((q : ℤ) ^ 2 * (3 * (s : ℤ) + 2 * (q : ℤ) * (p : ℤ) ^ e)) (by push_cast; ring)
    exact ((PDiv.pow_p p (2 * e)).mul_zero hpoly).div_nat_coprime
      ((hcs.pow_left 3).mul_left (hcqs.pow_left 2))
  simpa using hrem.sub hp hlin

private lemma qoj {p m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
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
      rw [ql] at ht ⊢
      have qj : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨by have := qdk (ql.mpr ht); omega, fun hsub => ht.2 ?_⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ qj)
    · intro a ha b hb hab; rw [ql] at ha hb; omega
    · intro t ht
      rw [ql] at ht
      have ht1 := qdk (ql.mpr ht)
      have qj : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨m * p ^ e - t, ql.mpr ⟨by omega, fun hsub => ht.2 ?_⟩, by omega⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ qj)
    · intro t ht; rw [ql] at ht; rw [Nat.sub_sub_self (by omega)]
  have h2E : (2 : ℚ) * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) =
      ((m : ℚ) * (p : ℚ) ^ e) *
        ∑ t ∈ USet p m e, ((t : ℚ) * ((m * p ^ e - t : ℕ) : ℚ))⁻¹ := by
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm := ql.mp ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := qdk ht; omega)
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
    have htm := ql.mp ht
    have hct : Nat.Coprime t p := qdj hp htm.2
    have qj : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
    have hnd_sub : ¬ p ∣ (m * p ^ e - t) := by
      intro hsub
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact htm.2 ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ qj))
    have hcsub : Nat.Coprime (m * p ^ e - t) p := qdj hp hnd_sub
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := qdk ht; omega)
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
    exact ((PDiv.pow_p p (3 * e)).mul_zero (qye ((m : ℤ) ^ 3) (by push_cast; ring))).div_nat_coprime
      ((hct.pow_left 3).mul_left hcsub)
  have hmid : PDiv p (3 * e) ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) *
      ∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) := by
    have h1 : PDiv p (2 * e) ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e)) :=
      (qye ((m : ℤ) ^ 2) (by push_cast; ring)).zero_mul (PDiv.pow_p p (2 * e))
    have h2 : PDiv p e (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) :=
      qzn hp hp5 he ⟨1, by norm_num⟩
    have hm := h1.mul h2
    rwa [show 2 * e + e = 3 * e by omega] at hm
  have hsq : PDiv p (3 * e) ((m : ℚ) * (p : ℚ) ^ e *
      ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e)) := by
    have h1 : PDiv p e ((m : ℚ) * (p : ℚ) ^ e) :=
      (PDiv.natCast p m).zero_mul (PDiv.pow_p p e)
    have hm := h1.mul (qxi (m := m) hp hp5 he)
    rwa [show e + 2 * e = 3 * e by omega] at hm
  have hcomb : 2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) + (m : ℚ) ^ 2 * (p : ℚ) ^ e * S2 p e =
      (2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) +
        (m : ℚ) * (p : ℚ) ^ e * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3)) -
      (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) -
      (m : ℚ) * (p : ℚ) ^ e * ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e) := by ring
  rw [hcomb]
  exact (hterm_id.sub hp hmid).sub hp hsq

private lemma qpj {p m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p (2 * v + 2) (E1 p (m * p ^ v)) := by
  have h1 := qoj (p := p) (m := m) (v := v) hp hp5
  have hS2 : PDiv p (v + 1) (S2 p (v + 1)) := qdx hp hp5 (by omega)
  have h2 : PDiv p (2 * v + 2) ((m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) := by
    have ha : PDiv p (v + 1) ((m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1)) :=
      (qye ((m : ℤ) ^ 2) (by push_cast; ring)).zero_mul (PDiv.pow_p p (v + 1))
    have hm := ha.mul hS2
    rwa [show v + 1 + (v + 1) = 2 * v + 2 by omega] at hm
  have h2E : PDiv p (2 * v + 2) (2 * E1 p (m * p ^ v)) := by
    have := (h1.mono (by omega : 2 * v + 2 ≤ 3 * (v + 1))).sub hp h2
    simpa using this
  exact PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (qhc hp hp5)
    (by simpa using h2E)


-- ============================================================
-- Step 7: Product identities for binomial coefficients
-- ============================================================

private lemma qma (n u : ℕ) :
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

private lemma qky {R : Type*} [CommMonoid R] (p u : ℕ) (hp : p.Prime)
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

private lemma qez (p b : ℕ) (_hp : p.Prime) :
    (Finset.Icc 1 (p * b)).filter (fun i => ¬ p ∣ i) = USet p b 1 := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc, ql, pow_one]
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

private lemma qfm (p a b : ℕ) (hp : p.Prime) (hba : b ≤ a) :
    (((p * a).choose (p * b) : ℕ) : ℚ) =
      ((a.choose b : ℕ) : ℚ) *
        ∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) := by
  set d := a - b
  have ha : d + b = a := Nat.sub_add_cancel hba
  have hpa : p * d + p * b = p * a := by rw [← mul_add, ha]
  rw [← hpa, ← ha, qma, qma]
  rw [qky p (p * b) hp]
  rw [Nat.mul_div_cancel_left b hp.pos, qez p b hp]
  congr 1
  · refine Finset.prod_congr rfl fun t ht => ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
    push_cast
    field_simp [hp0, ht0]
  · refine Finset.prod_congr rfl fun t ht => ?_
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := qdk ht; omega)
    push_cast
    field_simp [ht0]
    ring

private lemma qbe (p b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Even (USet p b 1).card := by
  have hcard : (USet p b 1).card = b * (p - 1) := by
    have hsum : (USet p b 1).card = ∑ _t ∈ USet p b 1, (1 : ℕ) := by simp
    rw [hsum, qhm p b 1 le_rfl]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range]
    rw [qgi hp, Nat.card_Ico]
  rw [hcard]
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hp_odd with ⟨k, rfl⟩
  rw [Nat.add_sub_cancel]
  exact ⟨b * k, by ring⟩

private lemma qay (p a b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hba : b ≤ a) :
    (∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ))) =
      ∏ s ∈ USet p b 1, (1 + ((-(p * a : ℤ) : ℚ)) / (s : ℚ)) := by
  have qb : b * p = p * b := mul_comm b p
  have h1 : ∀ t ∈ USet p b 1,
      (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) =
        (((p * a : ℚ) - ((p * b - t : ℕ) : ℚ)) / (t : ℚ)) := by
    intro t ht
    have htm := ql.mp ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := qdk ht; omega)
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
      rw [ql] at ht ⊢
      rw [pow_one, qb] at ht ⊢
      have ht1 := qdk (ql.mpr (by rw [pow_one, qb]; exact ht))
      have hpb : p ∣ p * b := dvd_mul_right p b
      refine ⟨by omega, fun hsub => ht.2 ?_⟩
      have hadd : p * b - t + t = p * b := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpb)
    · intro x hx y hy hxy
      rw [ql, pow_one, qb] at hx hy; omega
    · intro s hs
      rw [ql, pow_one, qb] at hs
      have hs1 := qdk (ql.mpr (by rw [pow_one, qb]; exact hs))
      have hpb : p ∣ p * b := dvd_mul_right p b
      refine ⟨p * b - s, ql.mpr ⟨by rw [pow_one, qb]; omega, fun hsub => hs.2 ?_⟩, by omega⟩
      have hadd : p * b - s + s = p * b := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpb)
    · intro _ _; rfl
  rw [hnum, ← Finset.prod_div_distrib]
  have h2 : ∀ s ∈ USet p b 1,
      ((p * a : ℚ) - (s : ℚ)) / (s : ℚ) = (-1 : ℚ) * (1 + ((-(p * a : ℤ) : ℚ)) / (s : ℚ)) := by
    intro s hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := qdk hs; omega)
    push_cast
    field_simp [hs0]
    ring
  rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const]
  have hev := qbe p b hp hp5
  rw [hev.neg_one_pow, one_mul]

-- ============================================================
-- Step 8: Kazandzidis's congruence via PDiv
-- ============================================================

private lemma qnc {p b x y : ℕ} {c : ℤ}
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
    have htm := ql.mp ht
    exact (qcj hcy).div_nat_coprime (qdj hp htm.2)
  have hquad := qjk hp (by omega) (USet p (m * p ^ x) 1)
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
  have hE1 : PDiv p (2 * x + 2) (E1 p (m * p ^ x)) := qpj hp hp5
  have hc : PDiv p (y + 1) (c : ℚ) := qcj hcy
  have hlin : PDiv p (2 * x + y + 3) ((c : ℚ) * E1 p (m * p ^ x)) := by
    have hm := hc.mul hE1
    rwa [show y + 1 + (2 * x + 2) = 2 * x + y + 3 by omega] at hm
  have hE2 : PDiv p (x + 1) (∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) := by
    have hblk := (qxi (p := p) (m := m) (e := x + 1) hp hp5 (by omega)).mono
      (by omega : x + 1 ≤ 2 * (x + 1))
    have hS2 : PDiv p (x + 1) ((m : ℚ) * S2 p (x + 1)) :=
      (PDiv.natCast p m).zero_mul (qdx hp hp5 (by omega))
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
    simpa using (hq1.sub hp hq2).div_nat_coprime (d := 2) (qhc hp hp5)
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

private lemma qpk {p a b x y : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hba : b ≤ a) (hxy : x ≤ y)
    (hax : p ^ x ∣ a) (hbx : p ^ x ∣ b)
    (hy : p ^ y ∣ a ∨ p ^ y ∣ b ∨ p ^ y ∣ (a - b)) :
    PDiv p (2 * x + y + 3)
      ((((p * a).choose (p * b) : ℕ) : ℚ) / ((a.choose b : ℕ) : ℚ) - 1) := by
  have hpos : 0 < a.choose b := Nat.choose_pos hba
  have hne : ((a.choose b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hratio : (((p * a).choose (p * b) : ℕ) : ℚ) / ((a.choose b : ℕ) : ℚ) =
      ∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) := by
    rw [qfm p a b hp hba]
    exact mul_div_cancel_left₀ _ hne
  rcases hy with hya | hyb | hyd
  · rw [hratio, qay p a b hp hp5 hba]
    have hcy : (p : ℤ) ^ (y + 1) ∣ -(p * a : ℤ) := by
      rcases hya with ⟨k, rfl⟩
      refine ⟨-(k : ℤ), ?_⟩
      push_cast
      ring
    exact qnc hp hp5 hxy hbx hcy
  · have hsym1 : (p * a).choose (p * b) = (p * a).choose (p * (a - b)) := by
      rw [← Nat.choose_symm (Nat.mul_le_mul_left p hba)]
      congr 1; exact (Nat.mul_sub_left_distrib p a b).symm
    have hsym2 : a.choose b = a.choose (a - b) := (Nat.choose_symm hba).symm
    rw [hsym1, hsym2]
    have hne' : ((a.choose (a - b) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le a b)).ne'
    have hratio' : (((p * a).choose (p * (a - b)) : ℕ) : ℚ) / ((a.choose (a - b) : ℕ) : ℚ) =
        ∏ t ∈ USet p (a - b) 1, (1 + ((p * (a - (a - b)) : ℕ) : ℚ) / (t : ℚ)) := by
      rw [qfm p a (a - b) hp (Nat.sub_le a b)]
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
    exact qnc hp hp5 hxy hdx hcy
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
    exact qnc hp hp5 hxy hbx hcy

-- ============================================================
-- Step 9: S_div (terms with p ∣ k) — term-by-term PDiv p (3*r)
-- ============================================================

private lemma PDiv.pow_sub_one {p k : ℕ} {q : ℚ} (hp : p.Prime)
    (h : PDiv p k (q - 1)) : ∀ m : ℕ, PDiv p k (q ^ m - 1)
  | 0 => by simp; exact qdc p k
  | m + 1 => by
    have ih := PDiv.pow_sub_one hp h m
    have hq0 : PDiv p 0 q := by
      have := (h.mono (Nat.zero_le k)).add hp (qlp p 1)
      simpa using this
    have hrew : q ^ (m + 1) - 1 = q * (q ^ m - 1) + (q - 1) := by ring
    rw [hrew]
    exact (hq0.zero_mul ih).add hp h

private lemma PDiv.mul_sub_one {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k (q₁ - 1)) (h₂ : PDiv p k (q₂ - 1)) :
    PDiv p k (q₁ * q₂ - 1) := by
  have hq10 : PDiv p 0 q₁ := by
    have := (h₁.mono (Nat.zero_le k)).add hp (qlp p 1)
    simpa using this
  have hrew : q₁ * q₂ - 1 = q₁ * (q₂ - 1) + (q₁ - 1) := by ring
  rw [hrew]
  exact (hq10.zero_mul h₂).add hp h₁


-- ============================================================
-- Step 9: Ballot numbers B(n, k) and connection to a, r, u
-- ============================================================

private def B (n k : ℕ) : ℤ :=
  if k = 0 then 1 else ((n + 2 * k - 1).choose k : ℤ) - ((n + 2 * k - 1).choose (k - 1) : ℤ)

private lemma B_zero (n : ℕ) : B n 0 = 1 := rfl

private lemma qid (n k : ℕ) (hn : 1 ≤ n) :
    (B n k : ℚ) = (n : ℚ) / ((n : ℚ) + 2 * (k : ℚ)) * (((n + 2 * k).choose k : ℕ) : ℚ) := by
  by_cases hk : k = 0
  · subst hk
    simp only [B_zero, Int.cast_one, Nat.cast_zero, mul_zero, add_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one]
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_self hn0).symm
  · have hk1 : 1 ≤ k := by omega
    simp only [B, if_neg hk, Int.cast_sub, Int.cast_natCast]
    have hden : (n : ℚ) + 2 * (k : ℚ) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff hden]
    have h1 : (n + 2 * k) * (n + 2 * k - 1).choose (k - 1) = k * (n + 2 * k).choose k := by
      have h := Nat.add_one_mul_choose_eq (n + 2 * k - 1) (k - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n + 2 * k), Nat.sub_add_cancel hk1] at h
      linarith
    have h2 : (n + 2 * k).choose k = (n + 2 * k - 1).choose (k - 1) + (n + 2 * k - 1).choose k := by
      have h := Nat.choose_succ_succ (n + 2 * k - 1) (k - 1)
      simp only [Nat.succ_eq_add_one] at h
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n + 2 * k), Nat.sub_add_cancel hk1] at h
      exact h
    have h1q : ((n : ℚ) + 2 * (k : ℚ)) * (((n + 2 * k - 1).choose (k - 1) : ℕ) : ℚ) =
        (k : ℚ) * (((n + 2 * k).choose k : ℕ) : ℚ) := by
      have := congrArg (Nat.cast (R := ℚ)) h1
      simpa [Nat.cast_mul, Nat.cast_add] using this
    have h2q : (((n + 2 * k).choose k : ℕ) : ℚ) =
        (((n + 2 * k - 1).choose (k - 1) : ℕ) : ℚ) + (((n + 2 * k - 1).choose k : ℕ) : ℚ) := by
      exact_mod_cast h2
    nlinarith

private lemma qll (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (B n k : ℚ) = (n : ℚ) / (k : ℚ) * (((n + 2 * k - 1).choose (k - 1) : ℕ) : ℚ) := by
  rw [qid n k hn]
  have h1 : (n + 2 * k) * (n + 2 * k - 1).choose (k - 1) = k * (n + 2 * k).choose k := by
    have h := Nat.add_one_mul_choose_eq (n + 2 * k - 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n + 2 * k), Nat.sub_add_cancel hk] at h
    linarith
  have h1q : ((n : ℚ) + 2 * (k : ℚ)) * (((n + 2 * k - 1).choose (k - 1) : ℕ) : ℚ) =
      (k : ℚ) * (((n + 2 * k).choose k : ℕ) : ℚ) := by
    have := congrArg (Nat.cast (R := ℚ)) h1
    simpa [Nat.cast_mul, Nat.cast_add] using this
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (n : ℚ) + 2 * (k : ℚ) ≠ 0 := by positivity
  field_simp [hk0, hden]
  linarith

private lemma B_rec (n k : ℕ) :
    B (n + 1) (k + 1) = (if n = 0 then 0 else B n (k + 1)) + B (n + 2) k := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [↓reduceIte, zero_add]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [B, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      decide
    · have hk1 : 1 ≤ k := by omega
      simp only [B, Nat.succ_ne_zero, if_neg hk0, ↓reduceIte]
      have h1 : (1 + 2 * (k + 1) - 1) = (2 * k + 1) + 1 := by omega
      have h2 : (2 + 2 * k - 1) = 2 * k + 1 := by omega
      rw [h1, h2]
      have hc1 := Nat.choose_succ_succ (2 * k + 1) k
      simp only [Nat.succ_eq_add_one] at hc1
      have hc2 : (2 * k + 1 + 1).choose k = (2 * k + 1).choose (k - 1) + (2 * k + 1).choose k := by
        have h := Nat.choose_succ_succ (2 * k + 1) (k - 1)
        simp only [Nat.succ_eq_add_one] at h
        rwa [Nat.sub_add_cancel hk1] at h
      have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]
        congr 1; omega
      simp only [Nat.add_sub_cancel]
      have h1z : (((2 * k + 1 + 1).choose (k + 1) : ℕ) : ℤ) =
          (((2 * k + 1).choose k : ℕ) : ℤ) + (((2 * k + 1).choose (k + 1) : ℕ) : ℤ) := by
        exact_mod_cast hc1
      have h2z : (((2 * k + 1 + 1).choose k : ℕ) : ℤ) =
          (((2 * k + 1).choose (k - 1) : ℕ) : ℤ) + (((2 * k + 1).choose k : ℕ) : ℤ) := by
        exact_mod_cast hc2
      have hsz : (((2 * k + 1).choose (k + 1) : ℕ) : ℤ) = (((2 * k + 1).choose k : ℕ) : ℤ) := by
        exact_mod_cast hsym
      linarith
  · simp only [if_neg hn0]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [B, Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right]
      have h1 : n + 1 + 2 * 1 - 1 = n + 2 := by omega
      have h2 : n + 2 * 1 - 1 = n + 1 := by omega
      rw [h1, h2, Nat.choose_one_right, Nat.choose_one_right]
      push_cast; ring
    · have hk1 : 1 ≤ k := by omega
      simp only [B, Nat.succ_ne_zero, if_neg hk0, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : n + 1 + 2 * (k + 1) - 1 = (n + 2 * k + 1) + 1 := by omega
      have h2 : n + 2 * (k + 1) - 1 = n + 2 * k + 1 := by omega
      have h3 : n + 2 + 2 * k - 1 = n + 2 * k + 1 := by omega
      rw [h1, h2, h3]
      have hc1 := Nat.choose_succ_succ (n + 2 * k + 1) k
      simp only [Nat.succ_eq_add_one] at hc1
      have hc2 : (n + 2 * k + 1 + 1).choose k =
          (n + 2 * k + 1).choose (k - 1) + (n + 2 * k + 1).choose k := by
        have h := Nat.choose_succ_succ (n + 2 * k + 1) (k - 1)
        simp only [Nat.succ_eq_add_one] at h
        rwa [Nat.sub_add_cancel hk1] at h
      have h1z : (((n + 2 * k + 1 + 1).choose (k + 1) : ℕ) : ℤ) =
          (((n + 2 * k + 1).choose k : ℕ) : ℤ) + (((n + 2 * k + 1).choose (k + 1) : ℕ) : ℤ) := by
        exact_mod_cast hc1
      have h2z : (((n + 2 * k + 1 + 1).choose k : ℕ) : ℤ) =
          (((n + 2 * k + 1).choose (k - 1) : ℕ) : ℤ) + (((n + 2 * k + 1).choose k : ℕ) : ℤ) := by
        exact_mod_cast hc2
      linarith

private noncomputable def Cser : PowerSeries ℤ := PowerSeries.mk fun m => (catalan m : ℤ)
private noncomputable def Cneg : PowerSeries ℤ := PowerSeries.mk fun m => (-1 : ℤ) ^ m * (catalan m : ℤ)

private lemma Cser_eq : Cser = 1 + PowerSeries.X * Cser ^ 2 := by
  ext m
  cases m with
  | zero =>
    simp [Cser, catalan_zero]
  | succ m =>
    rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), zero_add,
      PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul]
    simp only [Cser, PowerSeries.coeff_mk]
    rw [catalan_succ', Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Nat.cast_mul]

private lemma qic (k n : ℕ) :
    PowerSeries.coeff k (Cser ^ n) = if n = 0 then (if k = 0 then 1 else 0) else B n k := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [Cser, catalan_zero, B_zero]
  | succ k ihk =>
    induction n with
    | zero => simp
    | succ n ihn =>
      have hpow : Cser ^ (n + 1) = Cser ^ n + PowerSeries.X * Cser ^ (n + 2) := by
        calc Cser ^ (n + 1) = Cser ^ n * Cser := pow_succ _ _
          _ = Cser ^ n * (1 + PowerSeries.X * Cser ^ 2) := by rw [← Cser_eq]
          _ = Cser ^ n + PowerSeries.X * (Cser ^ n * Cser ^ 2) := by ring
          _ = Cser ^ n + PowerSeries.X * Cser ^ (n + 2) := by rw [← pow_add]
      rw [hpow, map_add, PowerSeries.coeff_succ_X_mul, ihn, ihk (n + 2)]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [B_rec n k]

private lemma qmh (n k : ℕ) :
    PowerSeries.coeff k (Cneg ^ n) = (-1 : ℤ) ^ k * PowerSeries.coeff k (Cser ^ n) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [ih x.1]
    simp only [Cneg, Cser, PowerSeries.coeff_mk]
    have hpow : (-1 : ℤ) ^ x.1 * (-1 : ℤ) ^ x.2 = (-1 : ℤ) ^ k := by
      rw [← pow_add, hx]
    calc (-1 : ℤ) ^ x.1 * PowerSeries.coeff x.1 (Cser ^ n) * ((-1 : ℤ) ^ x.2 * (catalan x.2 : ℤ))
        = ((-1 : ℤ) ^ x.1 * (-1 : ℤ) ^ x.2) * (PowerSeries.coeff x.1 (Cser ^ n) * (catalan x.2 : ℤ)) := by ring
      _ = (-1 : ℤ) ^ k * (PowerSeries.coeff x.1 (Cser ^ n) * (catalan x.2 : ℤ)) := by rw [hpow]

private lemma qnm (m : ℕ) :
    PowerSeries.coeff m (Cser * Cneg) = OMA.S_oeis_a333563.H m := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a Cser * PowerSeries.coeff b Cneg)]
  simp only [Cser, Cneg, OMA.S_oeis_a333563.H, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma qgz (m : ℕ) : OMA.S_oeis_a333563.H (2 * m + 1) = 0 := by
  have hneg : OMA.S_oeis_a333563.H (2 * m + 1) = -OMA.S_oeis_a333563.H (2 * m + 1) := by
    simp only [OMA.S_oeis_a333563.H, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ => 2 * m + 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨2 * m + 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      have hsub : 2 * m + 1 - (2 * m + 1 - i) = i := by omega
      rw [hsub]
      have hpar : (-1 : ℤ) ^ (2 * m + 1 - i) = -((-1 : ℤ) ^ i) := by
        have h1 : (-1 : ℤ) ^ (2 * m + 1 - i) * (-1 : ℤ) ^ i = -1 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [pow_add, pow_mul]; norm_num
        have h2 : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℤ) ^ (2 * m + 1 - i)
            = ((-1 : ℤ) ^ (2 * m + 1 - i) * (-1 : ℤ) ^ i) * (-1 : ℤ) ^ i := by rw [mul_assoc, h2, mul_one]
          _ = -((-1 : ℤ) ^ i) := by rw [h1]; ring
      rw [hpar]; ring
  linarith

private lemma qyo (n : ℕ) :
    ∀ m, PowerSeries.coeff (2 * m) ((Cser * Cneg) ^ n) = PowerSeries.coeff m (OMA.S_oeis_a333563.G ^ n) ∧
         PowerSeries.coeff (2 * m + 1) ((Cser * Cneg) ^ n) = 0 := by
  induction n with
  | zero =>
    intro m
    cases m with
    | zero => simp
    | succ m =>
      constructor
      · rw [pow_zero, pow_zero, PowerSeries.coeff_one, PowerSeries.coeff_one,
          if_neg (by omega), if_neg (by omega)]
      · rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega)]
  | succ n ih =>
    intro m
    constructor
    · rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      have hfilt : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * m),
            PowerSeries.coeff x.1 ((Cser * Cneg) ^ n) * PowerSeries.coeff x.2 (Cser * Cneg)) =
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (2 * m)).filter (fun x => Even x.1),
            PowerSeries.coeff x.1 ((Cser * Cneg) ^ n) * PowerSeries.coeff x.2 (Cser * Cneg) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hev
        · rfl
        · rw [Nat.not_even_iff_odd] at hev
          rcases hev with ⟨t, ht⟩
          rw [ht, (ih t).2, zero_mul]
      rw [hfilt]
      refine Finset.sum_bij (fun x _ => (x.1 / 2, x.2 / 2)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        rcases hx.2 with ⟨a, ha⟩
        omega
      · intro x hx y hy hxy
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
        rcases hx.2 with ⟨ax, hax⟩; rcases hy.2 with ⟨ay, hay⟩
        have h1 := congrArg Prod.fst hxy
        have h2 := congrArg Prod.snd hxy
        exact Prod.ext (by omega) (by omega)
      · intro y hy
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
        refine ⟨(2 * y.1, 2 * y.2), ?_, by simp⟩
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by omega, ⟨y.1, by ring⟩⟩
      · intro x hx
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rcases hx.2 with ⟨a, ha⟩
        have hx1 : x.1 = 2 * a := by omega
        have hx2 : x.2 = 2 * (m - a) := by omega
        rw [hx1, hx2, (ih a).1, qnm]
        simp only [OMA.S_oeis_a333563.G, PowerSeries.coeff_mk]
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    · rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rcases Nat.even_or_odd x.1 with ⟨a, ha⟩ | ⟨a, ha⟩
      · have hx2 : x.2 = 2 * (m - a) + 1 := by omega
        rw [hx2, qnm, qgz, mul_zero]
      · rw [ha, (ih a).2, zero_mul]

private lemma a_eq_sum_B (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a333563.a n =
      ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * B n k * B n (2 * n - k) := by
  rw [OMA.S_oeis_a333563.a, ← (qyo n n).1, mul_pow,
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a (Cser ^ n) * PowerSeries.coeff b (Cneg ^ n))]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [qmh, qic, qic, if_neg (by omega), if_neg (by omega)]
  have hpar : (-1 : ℤ) ^ (2 * n - k) = (-1 : ℤ) ^ k := by
    have h1 : (-1 : ℤ) ^ (2 * n - k) * (-1 : ℤ) ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega), pow_mul]; norm_num
    have h2 : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℤ) ^ (2 * n - k)
        = ((-1 : ℤ) ^ (2 * n - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ k := by rw [mul_assoc, h2, mul_one]
      _ = (-1 : ℤ) ^ k := by rw [h1, one_mul]
  rw [hpar]; ring

private lemma r_eq_sum_B (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a333563.r n =
      ((∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * B n k * B n (2 * n - k) : ℤ) : ℚ) := by
  rw [OMA.S_oeis_a333563.r, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    qid n k hn, qid n (2 * n - k) hn]
  have h5n : n + 2 * (2 * n - k) = 5 * n - 2 * k := by omega
  have h5nq : (n : ℚ) + 2 * ((2 * n - k : ℕ) : ℚ) = 5 * (n : ℚ) - 2 * (k : ℚ) := by
    rw [Nat.cast_sub (by omega : k ≤ 2 * n), Nat.cast_mul]; push_cast; ring
  rw [h5n, h5nq, div_eq_mul_inv, mul_inv]
  ring

private lemma u_eq_sum_B (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a333563.u n =
      ((∑ k ∈ Finset.range (n + 1), B n k * B n (2 * n - k) : ℤ) : ℚ) := by
  rw [OMA.S_oeis_a333563.u, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Int.cast_mul, qid n k hn, qid n (2 * n - k) hn]
  have h5n : n + 2 * (2 * n - k) = 5 * n - 2 * k := by omega
  have h5nq : (n : ℚ) + 2 * ((2 * n - k : ℕ) : ℚ) = 5 * (n : ℚ) - 2 * (k : ℚ) := by
    rw [Nat.cast_sub (by omega : k ≤ 2 * n), Nat.cast_mul]; push_cast; ring
  rw [h5n, h5nq, div_eq_mul_inv, mul_inv]
  ring

-- ============================================================
-- Step 10: Complementary Kummer carry bound for C(M+2j-1, j-1) * C(5M-2j-1, 2M-j-1)
-- ============================================================

private lemma qok {p M j d e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hMd : p ^ (e + d) ∣ M) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * M - 1)
    (he : padicValNat p j = e) :
    p ^ d ∣ ((M + 2 * j - 1).choose (j - 1) * (5 * M - 2 * j - 1).choose (2 * M - j - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  set C1 := (M + 2 * j - 1).choose (j - 1)
  set C2 := (5 * M - 2 * j - 1).choose (2 * M - j - 1)
  have hC1_pos : 0 < C1 := Nat.choose_pos (by omega)
  have hC2_pos : 0 < C2 := Nat.choose_pos (by omega)
  rw [padicValNat_dvd_iff_le (Nat.mul_ne_zero hC1_pos.ne' hC2_pos.ne'),
    padicValNat.mul hC1_pos.ne' hC2_pos.ne']
  set b := max (e + d + 1) (max (Nat.log p (M + 2 * j - 1) + 1) (Nat.log p (5 * M - 2 * j - 1) + 1))
  have hv1 : padicValNat p C1 =
      #{i ∈ Finset.Ico 1 b | p ^ i ≤ (j - 1) % p ^ i + (M + 2 * j - 1 - (j - 1)) % p ^ i} :=
    padicValNat_choose (by omega) (by omega)
  have hv2 : padicValNat p C2 =
      #{i ∈ Finset.Ico 1 b | p ^ i ≤ (2 * M - j - 1) % p ^ i + (5 * M - 2 * j - 1 - (2 * M - j - 1)) % p ^ i} :=
    padicValNat_choose (by omega) (by omega)
  rw [hv1, hv2]
  set S1 := {i ∈ Finset.Ico 1 b | p ^ i ≤ (j - 1) % p ^ i + (M + 2 * j - 1 - (j - 1)) % p ^ i}
  set S2 := {i ∈ Finset.Ico 1 b | p ^ i ≤ (2 * M - j - 1) % p ^ i + (5 * M - 2 * j - 1 - (2 * M - j - 1)) % p ^ i}
  have hsub : Finset.Ico (e + 1) (e + d + 1) ⊆ S1 ∪ S2 := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_union]
    have hi_b : i ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hpi_M : p ^ i ∣ M := dvd_trans (pow_dvd_pow p (by omega : i ≤ e + d)) hMd
    have hpi_ndvd_j : ¬ p ^ i ∣ j := by
      intro hd
      have := (padicValNat_dvd_iff_le (by omega : j ≠ 0)).mp hd
      omega
    set x := j % p ^ i
    have hx_lt : x < p ^ i := Nat.mod_lt j (pow_pos hp.pos i)
    have hx_pos : 1 ≤ x := by
      by_contra h0
      have hx0 : j % p ^ i = 0 := by omega
      exact hpi_ndvd_j (Nat.dvd_of_mod_eq_zero hx0)
    have hj_eq : j = p ^ i * (j / p ^ i) + x := (Nat.div_add_mod j (p ^ i)).symm
    have hmod1 : (j - 1) % p ^ i = x - 1 := by
      have : j - 1 = p ^ i * (j / p ^ i) + (x - 1) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (M + 2 * j - 1 - (j - 1)) % p ^ i = x := by
      have hrew : M + 2 * j - 1 - (j - 1) = M + j := by omega
      rcases hpi_M with ⟨qM, hqM⟩
      rw [hrew, hqM, Nat.mul_add_mod]
    have hmod3 : (2 * M - j - 1) % p ^ i = p ^ i - 1 - x := by
      have h2M : p ^ i ∣ 2 * M := dvd_mul_of_dvd_right hpi_M 2
      rcases h2M with ⟨q2, hq2⟩
      have hq_le : j / p ^ i + 1 ≤ q2 := by
        have hlt : p ^ i * (j / p ^ i) < p ^ i * q2 := by omega
        have := Nat.lt_of_mul_lt_mul_left hlt
        omega
      have hrew : 2 * M - j - 1 = p ^ i * (q2 - (j / p ^ i + 1)) + (p ^ i - 1 - x) := by
        have hmul : p ^ i * (q2 - (j / p ^ i + 1)) + p ^ i * (j / p ^ i) + p ^ i = p ^ i * q2 := by
          rw [← mul_add, ← mul_add_one, add_assoc, Nat.sub_add_cancel hq_le]
        omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hmod4 : (5 * M - 2 * j - 1 - (2 * M - j - 1)) % p ^ i = p ^ i - x := by
      have hrew0 : 5 * M - 2 * j - 1 - (2 * M - j - 1) = 3 * M - j := by omega
      have h3M : p ^ i ∣ 3 * M := dvd_mul_of_dvd_right hpi_M 3
      rcases h3M with ⟨q3, hq3⟩
      have hq_le : j / p ^ i + 1 ≤ q3 := by
        have hlt : p ^ i * (j / p ^ i) < p ^ i * q3 := by omega
        have := Nat.lt_of_mul_lt_mul_left hlt
        omega
      have hrew : 3 * M - j = p ^ i * (q3 - (j / p ^ i + 1)) + (p ^ i - x) := by
        have hmul : p ^ i * (q3 - (j / p ^ i + 1)) + p ^ i * (j / p ^ i) + p ^ i = p ^ i * q3 := by
          rw [← mul_add, ← mul_add_one, add_assoc, Nat.sub_add_cancel hq_le]
        omega
      rw [hrew0, hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hpi_odd : Odd (p ^ i) := (hp.odd_of_ne_two hp2).pow
    rcases hpi_odd with ⟨t, ht⟩
    by_cases hx_ge : t + 1 ≤ x
    · left
      simp only [S1, Finset.mem_filter]
      exact ⟨hi_b, by rw [hmod1, hmod2]; omega⟩
    · right
      simp only [S2, Finset.mem_filter]
      exact ⟨hi_b, by rw [hmod3, hmod4]; omega⟩
  calc d = (Finset.Ico (e + 1) (e + d + 1)).card := by rw [Nat.card_Ico]; omega
    _ ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2

-- ============================================================
-- Step 11: Termwise p^(3r) bounds for S_ndiv and S_div
-- ============================================================

private lemma qka {p M j d e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hMd : p ^ (e + d) ∣ M) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * M - 1)
    (he : padicValNat p j = e) :
    PDiv p (3 * d) ((B M j : ℚ) * (B M (2 * M - j) : ℚ)) := by
  by_cases hd0 : d = 0
  · subst hd0
    simpa using qye (B M j * B M (2 * M - j)) (by push_cast; ring)
  have : Fact p.Prime := ⟨hp⟩
  have hM1 : 1 ≤ M := by omega
  rw [qll M j hM1 hj1, qll M (2 * M - j) hM1 (by omega)]
  have hrew : (M : ℚ) / (j : ℚ) * (((M + 2 * j - 1).choose (j - 1) : ℕ) : ℚ) *
      ((M : ℚ) / ((2 * M - j : ℕ) : ℚ) * (((M + 2 * (2 * M - j) - 1).choose (2 * M - j - 1) : ℕ) : ℚ)) =
      ((M : ℚ) / (j : ℚ)) * ((M : ℚ) / ((2 * M - j : ℕ) : ℚ)) *
      ((((M + 2 * j - 1).choose (j - 1) * (5 * M - 2 * j - 1).choose (2 * M - j - 1) : ℕ) : ℚ)) := by
    have h5 : M + 2 * (2 * M - j) - 1 = 5 * M - 2 * j - 1 := by omega
    rw [h5, Nat.cast_mul]; ring
  rw [hrew]
  have qe : p ^ e ∣ j := he ▸ pow_padicValNat_dvd
  set j' := j / p ^ e
  have hj_eq : j = p ^ e * j' := (Nat.mul_div_cancel' qe).symm
  have hj'_ndvd : ¬ p ∣ j' := by
    intro hd
    have hd1 : p ^ (e + 1) ∣ j := by
      rw [pow_succ, hj_eq]; exact Nat.mul_dvd_mul_left (p ^ e) hd
    have := (padicValNat_dvd_iff_le (by omega : j ≠ 0)).mp hd1
    omega
  have hpe_M : p ^ e ∣ M := dvd_trans (pow_dvd_pow p (Nat.le_add_right e d)) hMd
  set M' := M / p ^ e
  have hM_eq : M = p ^ e * M' := (Nat.mul_div_cancel' hpe_M).symm
  have hM'_dvd : p ^ d ∣ M' := by
    rcases hMd with ⟨q, hq⟩
    have h1 : p ^ e * M' = p ^ e * (p ^ d * q) := by
      rw [← hM_eq, hq, pow_add]; ring
    exact ⟨q, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) h1⟩
  have hMj1 : PDiv p d ((M : ℚ) / (j : ℚ)) := by
    have hpe0 : (p : ℚ) ^ e ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hq : (M : ℚ) / (j : ℚ) = (M' : ℚ) / (j' : ℚ) := by
      rw [hM_eq, hj_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
      exact mul_div_mul_left _ _ hpe0
    rw [hq]
    exact (qyk hM'_dvd).div_nat_coprime (qdj hp hj'_ndvd)
  have hMj2 : PDiv p d ((M : ℚ) / ((2 * M - j : ℕ) : ℚ)) := by
    have h2Mj_eq : 2 * M - j = p ^ e * (2 * M' - j') := by
      rw [Nat.mul_sub_left_distrib, ← mul_assoc, mul_comm (p ^ e) 2, mul_assoc, ← hM_eq, ← hj_eq]
    have hpe0 : (p : ℚ) ^ e ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hq : (M : ℚ) / ((2 * M - j : ℕ) : ℚ) = (M' : ℚ) / ((2 * M' - j' : ℕ) : ℚ) := by
      rw [h2Mj_eq, hM_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
      exact mul_div_mul_left _ _ hpe0
    rw [hq]
    have hp_M' : p ∣ M' := dvd_trans (dvd_pow_self p hd0) hM'_dvd
    have hnd : ¬ p ∣ (2 * M' - j') := by
      intro hsub
      have hle : j' ≤ 2 * M' := by
        have : p ^ e * j' ≤ p ^ e * (2 * M') := by
          rw [← hj_eq, ← mul_assoc, mul_comm (p ^ e) 2, mul_assoc, ← hM_eq]; omega
        exact Nat.le_of_mul_le_mul_left this (pow_pos hp.pos e)
      have hadd : 2 * M' - j' + j' = 2 * M' := Nat.sub_add_cancel hle
      exact hj'_ndvd ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ dvd_mul_of_dvd_right hp_M' 2))
    exact (qyk hM'_dvd).div_nat_coprime (qdj hp hnd)
  have hC : PDiv p d ((((M + 2 * j - 1).choose (j - 1) * (5 * M - 2 * j - 1).choose (2 * M - j - 1) : ℕ) : ℚ)) :=
    qyk (qok hp hp2 hMd hj1 hj2 he)
  have hmul := (hMj1.mul hMj2).mul hC
  rwa [show d + d + d = 3 * d by omega] at hmul

private lemma qzm {p n r k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (_hn : 1 ≤ n) (_hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * (n * p ^ r) - 1)
    (hnd : ¬ p ∣ k) :
    ((p : ℤ) ^ (3 * r)) ∣ (B (n * p ^ r) k * B (n * p ^ r) (2 * (n * p ^ r) - k)) := by
  have : Fact p.Prime := ⟨hp⟩
  apply PDiv.int_dvd_of_pdiv hp
  rw [Int.cast_mul]
  have hMd : p ^ (0 + r) ∣ n * p ^ r := by simp [dvd_mul_left]
  have he : padicValNat p k = 0 := padicValNat.eq_zero_of_not_dvd hnd
  exact qka hp (by omega) hMd hk1 hk2 he

private lemma qof {p M j : ℕ} (hp : p.Prime) (hM : 1 ≤ M) :
    (B (p * M) (p * j) : ℚ) =
      (B M j : ℚ) *
        ((((p * (M + 2 * j)).choose (p * j) : ℕ) : ℚ) / (((M + 2 * j).choose j : ℕ) : ℚ)) := by
  rw [qid (p * M) (p * j) (Nat.mul_pos hp.pos hM), qid M j hM]
  have h1 : p * M + 2 * (p * j) = p * (M + 2 * j) := by ring
  rw [h1]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hc0 : (((M + 2 * j).choose j : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hd0 : (M : ℚ) + 2 * (j : ℚ) ≠ 0 := by positivity
  have hd1 : ((p * M : ℕ) : ℚ) + 2 * ((p * j : ℕ) : ℚ) = (p : ℚ) * ((M : ℚ) + 2 * (j : ℚ)) := by
    push_cast; ring
  rw [hd1, Nat.cast_mul]
  field_simp [hp0, hc0, hd0]

private lemma qax {p n r j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hj : j ≤ 2 * (n * p ^ (r - 1))) :
    ((p : ℤ) ^ (3 * r)) ∣
      (B (p * (n * p ^ (r - 1))) (p * j) * B (p * (n * p ^ (r - 1))) (2 * (p * (n * p ^ (r - 1))) - p * j) -
       B (n * p ^ (r - 1)) j * B (n * p ^ (r - 1)) (2 * (n * p ^ (r - 1)) - j)) := by
  have : Fact p.Prime := ⟨hp⟩
  set M := n * p ^ (r - 1)
  have hM1 : 1 ≤ M := Nat.mul_pos hn (pow_pos hp.pos _)
  have hMr : p ^ (r - 1) ∣ M := dvd_mul_left _ _
  apply PDiv.int_dvd_of_pdiv hp
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul]
  have h2sub : 2 * (p * M) - p * j = p * (2 * M - j) := by
    rw [Nat.mul_sub_left_distrib, mul_left_comm]
  rw [h2sub, qof hp hM1, qof hp hM1]
  set Q1 : ℚ := (((p * (M + 2 * j)).choose (p * j) : ℕ) : ℚ) / (((M + 2 * j).choose j : ℕ) : ℚ)
  set Q2 : ℚ := (((p * (M + 2 * (2 * M - j))).choose (p * (2 * M - j)) : ℕ) : ℚ) /
    (((M + 2 * (2 * M - j)).choose (2 * M - j) : ℕ) : ℚ)
  have hrew : (B M j : ℚ) * Q1 * ((B M (2 * M - j) : ℚ) * Q2) - (B M j : ℚ) * (B M (2 * M - j) : ℚ) =
      ((B M j : ℚ) * (B M (2 * M - j) : ℚ)) * (Q1 * Q2 - 1) := by ring
  rw [hrew]
  by_cases qe : p ^ (r - 1) ∣ j
  · have hQ1 : PDiv p (3 * r) (Q1 - 1) := by
      have h := qpk (p := p) (a := M + 2 * j) (b := j)
        (x := r - 1) (y := r - 1) hp hp5 (by omega) le_rfl
        (dvd_add hMr (dvd_mul_of_dvd_right qe 2)) qe (Or.inr (Or.inl qe))
      rwa [show 2 * (r - 1) + (r - 1) + 3 = 3 * r by omega] at h
    have qh : p ^ (r - 1) ∣ (2 * M - j) :=
      Nat.dvd_sub (dvd_mul_of_dvd_right hMr 2) qe
    have hQ2 : PDiv p (3 * r) (Q2 - 1) := by
      have h := qpk (p := p) (a := M + 2 * (2 * M - j)) (b := 2 * M - j)
        (x := r - 1) (y := r - 1) hp hp5 (by omega) le_rfl
        (dvd_add hMr (dvd_mul_of_dvd_right qh 2)) qh (Or.inr (Or.inl qh))
      rwa [show 2 * (r - 1) + (r - 1) + 3 = 3 * r by omega] at h
    have hQ12 : PDiv p (3 * r) (Q1 * Q2 - 1) := PDiv.mul_sub_one hp hQ1 hQ2
    have hBB : PDiv p 0 ((B M j : ℚ) * (B M (2 * M - j) : ℚ)) :=
      qye (B M j * B M (2 * M - j)) (by push_cast; ring)
    exact hBB.zero_mul hQ12
  · have hj0 : j ≠ 0 := fun h => qe (h ▸ dvd_zero _)
    have hj_lt : j ≤ 2 * M - 1 := by
      by_contra hge
      have : j = 2 * M := by omega
      exact qe (this ▸ dvd_mul_of_dvd_right hMr 2)
    set e := padicValNat p j
    have he_lt : e < r - 1 := by
      by_contra hge
      exact qe (dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd)
    set d := (r - 1) - e
    have hd1 : 1 ≤ d := by omega
    have hMd : p ^ (e + d) ∣ M := by rwa [show e + d = r - 1 by omega]
    have hBB : PDiv p (3 * d) ((B M j : ℚ) * (B M (2 * M - j) : ℚ)) :=
      qka hp (by omega) hMd (by omega) hj_lt rfl
    have hpe_M : p ^ e ∣ M := dvd_trans (pow_dvd_pow p (by omega : e ≤ r - 1)) hMr
    have hpe_j : p ^ e ∣ j := pow_padicValNat_dvd
    have hpe_2Mj : p ^ e ∣ (2 * M - j) := Nat.dvd_sub (dvd_mul_of_dvd_right hpe_M 2) hpe_j
    have hQ1 : PDiv p (3 * e + 3) (Q1 - 1) := by
      have h := qpk (p := p) (a := M + 2 * j) (b := j)
        (x := e) (y := e) hp hp5 (by omega) le_rfl
        (dvd_add hpe_M (dvd_mul_of_dvd_right hpe_j 2)) hpe_j (Or.inr (Or.inl hpe_j))
      rwa [show 2 * e + e + 3 = 3 * e + 3 by omega] at h
    have hQ2 : PDiv p (3 * e + 3) (Q2 - 1) := by
      have h := qpk (p := p) (a := M + 2 * (2 * M - j)) (b := 2 * M - j)
        (x := e) (y := e) hp hp5 (by omega) le_rfl
        (dvd_add hpe_M (dvd_mul_of_dvd_right hpe_2Mj 2)) hpe_2Mj (Or.inr (Or.inl hpe_2Mj))
      rwa [show 2 * e + e + 3 = 3 * e + 3 by omega] at h
    have hQ12 : PDiv p (3 * e + 3) (Q1 * Q2 - 1) := PDiv.mul_sub_one hp hQ1 hQ2
    have hmul := hBB.mul hQ12
    rwa [show 3 * d + (3 * e + 3) = 3 * r by omega] at hmul

private lemma sum_B_supercong {p n r c : ℕ} {sgn : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) (hc : c ≤ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ((p : ℤ) ^ (3 * r)) ∣
      ((∑ k ∈ Finset.range (c * (n * p ^ r) + 1),
          sgn ^ k * B (n * p ^ r) k * B (n * p ^ r) (2 * (n * p ^ r) - k)) -
       (∑ j ∈ Finset.range (c * (n * p ^ (r - 1)) + 1),
          sgn ^ j * B (n * p ^ (r - 1)) j * B (n * p ^ (r - 1)) (2 * (n * p ^ (r - 1)) - j))) := by
  set M := n * p ^ (r - 1)
  set N := n * p ^ r
  have hNpM : N = p * M := by
    simp only [N, M, mul_comm p, mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
  have hsplit : Finset.range (c * N + 1) =
      (Finset.range (c * N + 1)).filter (fun k => p ∣ k) ∪
      (Finset.range (c * N + 1)).filter (fun k => ¬ p ∣ k) := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint ((Finset.range (c * N + 1)).filter (fun k => p ∣ k))
      ((Finset.range (c * N + 1)).filter (fun k => ¬ p ∣ k)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  rw [hsplit, Finset.sum_union hdisj]
  have hsgn_p : ∀ j : ℕ, sgn ^ (p * j) = sgn ^ j := by
    intro j
    rcases hsgn with rfl | rfl
    · simp
    · rcases hp.odd_of_ne_two (by omega) with ⟨t, ht⟩
      rw [pow_mul, ht, pow_add, pow_mul]; norm_num
  have hdiv_sum : (∑ k ∈ (Finset.range (c * N + 1)).filter (fun k => p ∣ k),
        sgn ^ k * B N k * B N (2 * N - k)) =
      ∑ j ∈ Finset.range (c * M + 1),
        sgn ^ j * B (p * M) (p * j) * B (p * M) (2 * (p * M) - p * j) := by
    refine Finset.sum_bij (fun k _ => k / p) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_range]
      rcases hk.2 with ⟨j, rfl⟩
      rw [Nat.mul_div_cancel_left j hp.pos]
      have : p * j ≤ p * (c * M) := by rw [← mul_left_comm, ← hNpM]; omega
      have := Nat.le_of_mul_le_mul_left this hp.pos
      omega
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      rcases ha.2 with ⟨ja, rfl⟩; rcases hb.2 with ⟨jb, rfl⟩
      rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos] at hab
      rw [hab]
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨p * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right p j⟩,
        Nat.mul_div_cancel_left j hp.pos⟩
      have : p * j ≤ p * (c * M) := Nat.mul_le_mul_left p (by omega)
      rw [← mul_left_comm, ← hNpM] at this
      omega
    · intro k hk
      rw [Finset.mem_filter] at hk
      rcases hk.2 with ⟨j, rfl⟩
      rw [Nat.mul_div_cancel_left j hp.pos, hsgn_p j, hNpM]
  rw [hdiv_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine dvd_add ?_ ?_
  · refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hfac : sgn ^ j * B (p * M) (p * j) * B (p * M) (2 * (p * M) - p * j) -
          sgn ^ j * B M j * B M (2 * M - j) =
        sgn ^ j * (B (p * M) (p * j) * B (p * M) (2 * (p * M) - p * j) -
          B M j * B M (2 * M - j)) := by ring
    rw [hfac]
    have hj_le : j ≤ 2 * M := by
      have : c * M ≤ 2 * M := Nat.mul_le_mul_right M hc
      omega
    exact dvd_mul_of_dvd_right (qax hp hp5 hn hr hj_le) _
  · refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hk1 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      exact hk.2 (this ▸ dvd_zero p)
    have hk2 : k ≤ 2 * N - 1 := by
      have hcN : c * N ≤ 2 * N := Nat.mul_le_mul_right N hc
      have hne : k ≠ 2 * N := fun h => hk.2 (h ▸ dvd_mul_of_dvd_right (hNpM ▸ dvd_mul_right p M) 2)
      omega
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (qzm hp hp5 hn hr hk1 hk2 hk.2) _

end OMA_A333563

theorem OMA.solution : type_of% @OMA.S_oeis_a333563.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p n k hp hp5 hn hk
    rw [Int.modEq_iff_dvd]
    have h1 := OMA_A333563.sum_B_supercong (c := 2) (sgn := -1) hp hp5 hn hk le_rfl (Or.inr rfl)
    rw [← OMA_A333563.a_eq_sum_B (n * p ^ k) (Nat.mul_pos hn (pow_pos hp.pos _)),
        ← OMA_A333563.a_eq_sum_B (n * p ^ (k - 1)) (Nat.mul_pos hn (pow_pos hp.pos _))] at h1
    simpa [neg_sub] using dvd_neg.mpr h1
  · intro p n k hp hp5 hn hk
    have h1 := OMA_A333563.sum_B_supercong (c := 1) (sgn := -1) hp hp5 hn hk (by omega) (Or.inr rfl)
    simp only [one_mul] at h1
    rcases h1 with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [OMA_A333563.r_eq_sum_B (n * p ^ k) (Nat.mul_pos hn (pow_pos hp.pos _)),
        OMA_A333563.r_eq_sum_B (n * p ^ (k - 1)) (Nat.mul_pos hn (pow_pos hp.pos _)),
        ← Int.cast_sub, hz]
    push_cast; rfl
  · intro p n k hp hp5 hn hk
    have h1 := OMA_A333563.sum_B_supercong (c := 1) (sgn := 1) hp hp5 hn hk (by omega) (Or.inl rfl)
    simp only [one_mul, one_pow, one_mul] at h1
    rcases h1 with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [OMA_A333563.u_eq_sum_B (n * p ^ k) (Nat.mul_pos hn (pow_pos hp.pos _)),
        OMA_A333563.u_eq_sum_B (n * p ^ (k - 1)) (Nat.mul_pos hn (pow_pos hp.pos _)),
        ← Int.cast_sub, hz]
    push_cast; rfl
