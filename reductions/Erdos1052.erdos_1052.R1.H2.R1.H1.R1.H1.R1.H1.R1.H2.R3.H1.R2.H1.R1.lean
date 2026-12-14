import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1
-- Credit: @Quasar0411
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
The class `a = padicValNat 2 n ≡ 4 (mod 8)`, `a ≥ 64`, kernel `3 ^ 7`: split on `13 ∣ n`, after forcing `5 ∣ n` and
`7 ∣ n`.

This is the split of @cole-dexter's merged reduction
`reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.lean`, which treats the same class
(kernel `3 ^ 7`, `a ≡ 4 (mod 8)`) for a cousin step. The lemmas `hK37`, `seventeen_dvd`, `ge_of_dvd5`, `ge_of_dvd7`,
`ge_of_dvd11`, `ge_of_dvd13`, `pay_cases`, `prod_le_of_subset`, `fprod3`, `sum_v3_le_seven` and `core` below are copied
from that file without change, and `main` follows its `main`; all credit for them to @cole-dexter. The only
difference: this step asks for a contradiction when `a ≥ 64` (not for a bound on `a`), so the two hypotheses carry
`64 ≤ a` and end in `False`, and the small case `a = 4` of the cousin does not occur.

What `core` proves without hypotheses: if `a ≥ 12` then `5` and `7` divide `n`. The kernel gives
`3 ^ 7 + 1 = 4 * 547`, `547 + 1 = 4 * 137`, `137 + 1 = 2 * 3 * 23`, and the class of `a` gives the root `17` of
`2 ^ a + 1`. The Graham path bound `master_gen` (from the ancestor reduction `...R1.H2.R1.H1.R1`) is applied with the
exact weights of the closed chain `23 <- 137 <- 547` and of the root `17`; if `7` or `5` is missing the abundancy is at
most `1.9234 < 2`.

Why this split: both cases are already proved upstream for the cousin step, by finite searches that choose the bound
`63`, that is, they refute `a ≥ 64`, and that use lemmas of the ancestor reduction `...R1.H2.R1.H1.R1` only (plus
`seventeen_dvd`, kept here under the same name).
* `H2` (`13 ∤ n`) is what the merged proof of step `...R1.H2.R3.H2.R1.H2` refutes (search `Bound47Search` by @Saevarl,
  method of @aroth01).
* `H1` (`13 ∣ n`) is the cousin step `...R1.H2.R3.H2.R1.H1`, which @PastaPastaPasta's merged reduction
  `...R1.H2.R3.H2.R1.H1.R1` splits by `19`, `47`, `103` into four cases, each with a merged proof (`19 ∣ n`:
  `Bound19Search`, @Saevarl; the other three: `SuppliersT4002`, `SuppliersT4003`, `SuppliersT4004`, @epowell40).
  The same four-way split is planned for `H1` here.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen mersenne_bound one_add_le_B B_anti
  two_pow_of_no_odd_prime kernel_balance_one prod_le_pow_of_card)

/-- No unitary perfect `2 ^ a * 3 ^ 7 * (squarefree)` with `a ≥ 64`, `a ≡ 4 (mod 8)` and `5`, `7`, `13` dividing
`n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 64 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n → False

/-- No unitary perfect `2 ^ a * 3 ^ 7 * (squarefree)` with `a ≥ 64`, `a ≡ 4 (mod 8)`, `5` and `7` dividing `n`
and `13` not dividing `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 64 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → False

-- The eleven lemmas from here to `core` are @cole-dexter's, copied without change.

lemma hK37 : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) := by
  intro c hc hd
  exact Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))

lemma seventeen_dvd {m : ℕ} (hm : m % 8 = 4) : 17 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k + 4 := ⟨m / 8, by omega⟩
  have h : 2 ^ (8 * k + 4) % 17 = 16 := by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  exact Nat.dvd_of_mod_eq_zero (by omega)

lemma ge_of_dvd5 {p : ℕ} (hp : p.Prime) (h : 5 ∣ p + 1) : 19 ≤ p := by
  by_contra hlt
  have h' : p = 4 ∨ p = 9 ∨ p = 14 := by omega
  rcases h' with rfl | rfl | rfl <;> norm_num at hp

lemma ge_of_dvd7 {p : ℕ} (hp : p.Prime) (h : 7 ∣ p + 1) (h13 : p ≠ 13) : 41 ≤ p := by
  by_contra hlt
  have h' : p = 6 ∨ p = 20 ∨ p = 27 ∨ p = 34 := by omega
  rcases h' with rfl | rfl | rfl | rfl <;> norm_num at hp

lemma ge_of_dvd11 {p : ℕ} (hp : p.Prime) (h : 11 ∣ p + 1) : 43 ≤ p := by
  by_contra hlt
  have h' : p = 10 ∨ p = 21 ∨ p = 32 := by omega
  rcases h' with rfl | rfl | rfl <;> norm_num at hp

lemma ge_of_dvd13 {p : ℕ} (hp : p.Prime) (h : 13 ∣ p + 1) : 103 ≤ p := by
  by_contra hlt
  have h' : p = 12 ∨ p = 25 ∨ p = 38 ∨ p = 51 ∨ p = 64 ∨ p = 77 ∨ p = 90 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

lemma pay_cases {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h3 : 3 ∣ q + 1)
    (hleaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({3} : Finset ℕ))
    (h17 : q ≠ 17) (h23 : q ≠ 23) : q = 5 ∨ q = 11 ∨ 47 ≤ q := by
  have h29 : q ≠ 29 := by
    rintro rfl
    have := hleaf 5 (by norm_num) (by norm_num) (by norm_num)
    simp at this
  have h41 : q ≠ 41 := by
    rintro rfl
    have := hleaf 7 (by norm_num) (by norm_num) (by norm_num)
    simp at this
  by_contra h
  rw [not_or, not_or, not_le] at h
  obtain ⟨h5, h11, hlt⟩ := h
  have h' : q = 8 ∨ q = 14 ∨ q = 20 ∨ q = 26 ∨ q = 32 ∨ q = 35 ∨ q = 38 ∨ q = 44 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hq

lemma prod_le_of_subset {s t : Finset ℕ} {f : ℕ → ℚ} (h : s ⊆ t) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff h]
  have hone : (1 : ℚ) ≤ ∏ i ∈ t \ s, f i := by
    refine Finset.prod_induction f (fun x => (1 : ℚ) ≤ x) ?_ (le_refl 1) ?_
    · intro a b ha hb
      exact one_le_mul_of_one_le_of_one_le ha hb
    · intro i hi
      exact h1 i (Finset.mem_sdiff.mp hi).1
  calc ∏ i ∈ s, f i = 1 * ∏ i ∈ s, f i := (one_mul _).symm
    _ ≤ (∏ i ∈ t \ s, f i) * ∏ i ∈ s, f i :=
      mul_le_mul_of_nonneg_right hone (Finset.prod_nonneg h0)

lemma fprod3 (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, f x).factorization 3 = ∑ x ∈ s, (f x).factorization 3 := by
  rw [Nat.factorization_prod hf, Finsupp.finsetSum_apply]

lemma sum_v3_le_seven {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∑ p ∈ P, (p + 1).factorization 3 ≤ 7 := by
  have hcon := congrArg (fun x => x.factorization 3) E
  have hl1 : 2 ^ m + 1 ≠ 0 := by positivity
  have hl2 : (1 + 3 ^ 7 : ℕ) ≠ 0 := by norm_num
  have hl3 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hr1 : (2 ^ (m + 1) : ℕ) ≠ 0 := by positivity
  have hr2 : (3 ^ 7 : ℕ) ≠ 0 := by norm_num
  have hr3 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  rw [Nat.factorization_mul (mul_ne_zero hl1 hl2) hl3, Nat.factorization_mul hl1 hl2,
    Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
    fprod3 P (fun p => p + 1) (fun p _ => by omega)] at hcon
  rw [Nat.factorization_mul (mul_ne_zero hr1 hr2) hr3, Nat.factorization_mul hr1 hr2,
    Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
    fprod3 P (fun p => p) (fun p hp => (hP p hp).1.ne_zero)] at hcon
  have hz_2pow : ((2 ^ (m + 1) : ℕ)).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have := Nat.prime_three.dvd_of_dvd_pow hd
    norm_num at this
  have hz_37 : ((3 ^ 7 : ℕ)).factorization 3 = 7 := by
    rw [Nat.Prime.factorization_pow Nat.prime_three]
    simp
  have hz_prodP : ∑ p ∈ P, p.factorization 3 = 0 := Finset.sum_eq_zero fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      h3P (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hd) ▸ hp)
  rw [hz_2pow, hz_37, hz_prodP] at hcon
  omega

lemma core {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (hm : 12 ≤ m) (hm8 : m % 8 = 4)
    (hbad : 7 ∉ P ∨ 5 ∉ P) : False := by
  classical
  obtain ⟨S1, S2, S3, S4, -, -, S7, S8⟩ := facts hP hK37 E
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' =>
    h (Finset.mem_singleton.mp h')
  have h17d : 17 ∣ 2 ^ m + 1 := seventeen_dvd hm8
  have h17P : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) h17d
  have h547P : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num)
  have h137P : 137 ∈ P :=
    S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h23P : 23 ∈ P :=
    S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137P (by norm_num)
  -- the 3-adic budget outside 17, 23, 137
  have hbud : ∑ q ∈ P \ {17, 23, 137}, (q + 1).factorization 3 ≤ 3 := by
    have hsub : ({17, 23, 137} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h17P
      · exact h23P
      · exact h137P
    have hsum := Finset.sum_sdiff hsub (f := fun q => (q + 1).factorization 3)
    have h7 := sum_v3_le_seven hP h3P E
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_singleton] at hsum
    have hf17 : 2 ≤ ((17 + 1 : ℕ)).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
    have hf23 : 1 ≤ ((23 + 1 : ℕ)).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by norm_num) (by norm_num)
    have hf137 : 1 ≤ ((137 + 1 : ℕ)).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by norm_num) (by norm_num)
    omega
  obtain ⟨b7, hb7P, hb7N⟩ : ∃ b : ℚ, (7 ∈ P → b = 8 / 7 * (14 / 13 * (104 / 102))) ∧
      (7 ∉ P → b = 1) := by
    by_cases h : 7 ∈ P
    · exact ⟨8 / 7 * (14 / 13 * (104 / 102)), fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨1, fun h' => absurd h' h, fun _ => rfl⟩
  obtain ⟨c5, hc5P, hc5N⟩ : ∃ c : ℚ, (5 ∈ P → c = 4 / 3) ∧ (5 ∉ P → c = 24 / 23) := by
    by_cases h : 5 ∈ P
    · exact ⟨4 / 3, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨24 / 23, fun h' => absurd h' h, fun _ => rfl⟩
  have hb7 : 1 ≤ b7 ∧ b7 ≤ 8 / 7 * (14 / 13 * (104 / 102)) := by
    by_cases h : 7 ∈ P
    · rw [hb7P h]; norm_num
    · rw [hb7N h]; norm_num
  have hc5 : 24 / 23 ≤ c5 ∧ c5 ≤ 4 / 3 := by
    by_cases h : 5 ∈ P
    · rw [hc5P h]; norm_num
    · rw [hc5N h]; norm_num
  have hbc : b7 * c5 ≤ 4 / 3 := by
    rcases hbad with h | h
    · rw [hb7N h]; linarith [hc5.2]
    · rw [hc5N h]
      have := hb7.2
      have e : (8 : ℚ) / 7 * (14 / 13 * (104 / 102)) * (24 / 23) ≤ 4 / 3 := by norm_num
      nlinarith
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 1 else if p = 5 then 4 / 3 else if p = 7 then b7
    else if p = 13 then 14 / 13 * (104 / 102)
    else if p = 11 then 8 / 7
    else if p = 17 then 18 / 17
    else if p = 23 then 24 / 23 * (138 / 137 * (548 / 547))
    else if p = 137 then 138 / 137 * (548 / 547)
    else if p = 547 then 548 / 547
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ3 : β 3 = 1 := by simp [β]
  have hβ5 : β 5 = 4 / 3 := by simp [β]
  have hβ7 : β 7 = b7 := by simp [β]
  have hβ13 : β 13 = 14 / 13 * (104 / 102) := by simp [β]
  have hβ11 : β 11 = 8 / 7 := by simp [β]
  have hβ17 : β 17 = 18 / 17 := by simp [β]
  have hβ23 : β 23 = 24 / 23 * (138 / 137 * (548 / 547)) := by simp [β]
  have hβ137 : β 137 = 138 / 137 * (548 / 547) := by simp [β]
  have hβ547 : β 547 = 548 / 547 := by simp [β]
  have hβB : ∀ p : ℕ, p ≠ 3 → p ≠ 5 → p ≠ 7 → p ≠ 13 → p ≠ 11 → p ≠ 17 → p ≠ 23 → p ≠ 137 →
      p ≠ 547 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h3 h5 h7 h13 h11 h17 h23 h137 h547 => by
      simp [β, h3, h5, h7, h13, h11, h17, h23, h137, h547]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h3 : p = 3
    · exact absurd (h3 ▸ hp) h3P
    by_cases h5 : p = 5
    · subst h5; rw [hβ5]; norm_num
    by_cases h7 : p = 7
    · subst h7; rw [hβ7, hb7P hp]; norm_num
    by_cases h13 : p = 13
    · subst h13; rw [hβ13]; norm_num
    by_cases h11 : p = 11
    · subst h11; rw [hβ11]; norm_num
    by_cases h17 : p = 17
    · subst h17; rw [hβ17]; norm_num
    by_cases h23 : p = 23
    · subst h23; rw [hβ23]; norm_num
    by_cases h137 : p = 137
    · subst h137; rw [hβ137]; norm_num
    by_cases h547 : p = 547
    · subst h547; rw [hβ547]; norm_num
    · rw [hβB p h3 h5 h7 h13 h11 h17 h23 h137 h547]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen (N := {3}) hP hK37 (by norm_num) E β hB
    (fun p hp c hc hcd _ hne => by
      have hpp := (hP p hp).1
      have hup := (hB p hp).2
      by_cases h3 : c = 3
      · exact absurd (h3 ▸ hc) h3P
      by_cases h5 : c = 5
      · subst h5
        have hge := ge_of_dvd5 hpp hcd
        have h19 : β p ≤ 10 / 9 := hup.trans ((B_anti (by norm_num) hge).trans (by norm_num))
        rw [hβ5]
        have e : (1 + 1 / ((5 : ℕ) : ℚ)) = 6 / 5 := by norm_num
        rw [e]; linarith
      by_cases h7 : c = 7
      · subst h7
        rw [hβ7, hb7P hc]
        have e : (1 + 1 / ((7 : ℕ) : ℚ)) = 8 / 7 := by norm_num
        rw [e]
        by_cases hp13 : p = 13
        · subst hp13
          rw [hβ13]
        · have hge := ge_of_dvd7 hpp hcd hp13
          have h41 : β p ≤ 21 / 20 :=
            hup.trans ((B_anti (by norm_num) hge).trans (by norm_num))
          have e2 : (8 : ℚ) / 7 * (21 / 20) ≤ 8 / 7 * (14 / 13 * (104 / 102)) := by norm_num
          linarith
      by_cases h13 : c = 13
      · subst h13
        have hge := ge_of_dvd13 hpp hcd
        have h103 : β p ≤ 104 / 102 :=
          hup.trans ((B_anti (by norm_num) hge).trans (by norm_num))
        rw [hβ13]
        have e : (1 + 1 / ((13 : ℕ) : ℚ)) = 14 / 13 := by norm_num
        rw [e]; linarith
      by_cases h11 : c = 11
      · subst h11
        have hge := ge_of_dvd11 hpp hcd
        have h43 : β p ≤ 44 / 42 := hup.trans ((B_anti (by norm_num) hge).trans (by norm_num))
        rw [hβ11]
        have e : (1 + 1 / ((11 : ℕ) : ℚ)) = 12 / 11 := by norm_num
        rw [e]; linarith
      by_cases h17 : c = 17
      · subst h17
        exact absurd hcd (S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) h17d p hp)
      by_cases h23 : c = 23
      · subst h23
        have hp137 : p = 137 := S3 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) p hp 137
          h137P hcd (by norm_num)
        subst hp137
        rw [hβ23, hβ137]; norm_num
      by_cases h137 : c = 137
      · subst h137
        have hp547 : p = 547 := S3 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) p hp 547
          h547P hcd (by norm_num)
        subst hp547
        rw [hβ137, hβ547]; norm_num
      by_cases h547 : c = 547
      · subst h547
        exact absurd hcd
          (S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num) p hp)
      · exact absurd (hβB c h3 h5 h7 h13 h11 h17 h23 h137 h547) hne)
  have hβpos : ∀ q ∈ P, 0 < β q := fun q hq =>
    lt_of_lt_of_le (by positivity) (hB q hq).1
  -- the Mersenne leaves
  have hβ31 : β 31 = 32 / 30 := by
    rw [hβB 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hβ127 : β 127 = 128 / 126 := by
    rw [hβB 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hM : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP (Finset.mem_of_mem_filter q hq))).1)
      (fun q hq => ?_) (fun q hq => ?_) ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
      refine two_pow_of_no_odd_prime (fun c hc hc2 hcd => ?_)
      have hc3 : c = 3 := Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd)
      rw [hc3] at hcd
      exact hq3 hcd
    · have hqP := hLP (Finset.mem_of_mem_filter q hq)
      exact ⟨hβpos q hqP, (hB q hqP).2⟩
    · exact hβ3.ge
    · rw [hβ7]; exact hb7.1
    · rw [hβ31]; norm_num
    · rw [hβ127]; norm_num
  rw [hβ3, hβ7, hβ31, hβ127] at hM
  -- the paying leaves 17 and 23
  have hA : ∏ q ∈ (L.filter (fun q => 3 ∣ q + 1)).filter (fun q => q ∈ ({17, 23} : Finset ℕ)),
      β q ≤ 18 / 17 * (24 / 23 * (138 / 137 * (548 / 547))) := by
    have hsub : (L.filter (fun q => 3 ∣ q + 1)).filter (fun q => q ∈ ({17, 23} : Finset ℕ)) ⊆
        ({17, 23} : Finset ℕ) := fun q hq => (Finset.mem_filter.mp hq).2
    have h1 : ∀ i ∈ ({17, 23} : Finset ℕ), 1 ≤ β i := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · rw [hβ17]; norm_num
      · rw [hβ23]; norm_num
    refine (prod_le_of_subset hsub (fun q hq => (hβpos q (hLP (Finset.mem_of_mem_filter q
      (Finset.mem_of_mem_filter q hq)))).le) h1).trans ?_
    rw [Finset.prod_pair (by norm_num), hβ17, hβ23]
  -- the other paying leaves
  set L' := (L.filter (fun q => 3 ∣ q + 1)).filter (fun q => ¬ q ∈ ({17, 23} : Finset ℕ))
    with hL'
  have hL'mem : ∀ q ∈ L', q ∈ L ∧ 3 ∣ q + 1 ∧ q ≠ 17 ∧ q ≠ 23 := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq2
    exact ⟨hqL, hq3, hq2.1, hq2.2⟩
  have hL'sub : L' ⊆ P \ {17, 23, 137} := by
    intro q hq
    obtain ⟨hqL, hq3, h17, h23⟩ := hL'mem q hq
    refine Finset.mem_sdiff.mpr ⟨hLP hqL, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨h17, h23, ?_⟩
    rintro rfl
    have := hLleaf 137 hqL 23 (by norm_num) (by norm_num) (by norm_num)
    simp at this
  have hL'sum : ∑ q ∈ L', (q + 1).factorization 3 ≤ 3 :=
    (Finset.sum_le_sum_of_subset hL'sub).trans hbud
  have hval : ∀ q ∈ L', 1 ≤ (q + 1).factorization 3 := fun q hq =>
    Nat.prime_three.factorization_pos_of_dvd (by omega) (hL'mem q hq).2.1
  have hcard : L'.card ≤ 3 := by
    have h := Finset.card_nsmul_le_sum L' (fun q => (q + 1).factorization 3) 1 hval
    simp only [smul_eq_mul, mul_one] at h
    exact h.trans hL'sum
  have hw : ∀ q ∈ L', q ≠ 5 → q ≠ 11 → 0 ≤ β q ∧ β q ≤ 24 / 23 := by
    intro q hq h5 h11
    obtain ⟨hqL, hq3, h17, h23⟩ := hL'mem q hq
    have hqP := hLP hqL
    refine ⟨(hβpos q hqP).le, ?_⟩
    rcases pay_cases (hP q hqP).1 (hP q hqP).2 hq3 (hLleaf q hqL) h17 h23 with h | h | hge
    · exact absurd h h5
    · exact absurd h h11
    · exact (hB q hqP).2.trans ((B_anti (by norm_num) hge).trans (by norm_num))
  have key3 : ∀ S : Finset ℕ, S ⊆ L' → 5 ∉ S → 11 ∉ S → ∀ k : ℕ, S.card ≤ k →
      ∏ q ∈ S, β q ≤ (24 / 23) ^ k := fun S hS h5 h11 k hk =>
    prod_le_pow_of_card (by norm_num)
      (fun q hq => hw q (hS hq) (fun h => h5 (h ▸ hq)) (fun h => h11 (h ▸ hq))) hk
  have hBp : ∏ q ∈ L', β q ≤ c5 * (8 / 7) * (24 / 23) := by
    have hc5a := hc5.1
    by_cases h5 : 5 ∈ L'
    · have h5P : 5 ∈ P := hLP (hL'mem 5 h5).1
      have e5 := Finset.mul_prod_erase L' β h5
      rw [← e5, hβ5, hc5P h5P]
      by_cases h11 : 11 ∈ L'.erase 5
      · have e11 := Finset.mul_prod_erase (L'.erase 5) β h11
        have hk : ((L'.erase 5).erase 11).card ≤ 1 := by
          rw [Finset.card_erase_of_mem h11, Finset.card_erase_of_mem h5]
          omega
        have hS := key3 ((L'.erase 5).erase 11)
          (fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
          (fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl)
          (fun h => (Finset.mem_erase.mp h).1 rfl) 1 hk
        rw [← e11, hβ11]
        rw [pow_one] at hS
        nlinarith
      · have hk : (L'.erase 5).card ≤ 2 := by
          rw [Finset.card_erase_of_mem h5]
          omega
        have hS := key3 (L'.erase 5) (fun x hx => Finset.mem_of_mem_erase hx)
          (fun h => (Finset.mem_erase.mp h).1 rfl) h11 2 hk
        have e2 : ((24 : ℚ) / 23) ^ 2 ≤ 8 / 7 * (24 / 23) := by norm_num
        nlinarith
    · by_cases h11 : 11 ∈ L'
      · have e11 := Finset.mul_prod_erase L' β h11
        have hk : (L'.erase 11).card ≤ 2 := by
          rw [Finset.card_erase_of_mem h11]
          omega
        have hS := key3 (L'.erase 11) (fun x hx => Finset.mem_of_mem_erase hx)
          (fun h => h5 (Finset.mem_of_mem_erase h))
          (fun h => (Finset.mem_erase.mp h).1 rfl) 2 hk
        rw [← e11, hβ11]
        have e2 : ((24 : ℚ) / 23) ^ 2 = 24 / 23 * (24 / 23) := by norm_num
        rw [e2] at hS
        nlinarith
      · have hS := key3 L' (fun x hx => hx) h5 h11 3 hcard
        have e3 : ((24 : ℚ) / 23) ^ 3 ≤ 24 / 23 * (8 / 7) * (24 / 23) := by norm_num
        nlinarith
  -- assembling
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => 3 ∣ q + 1))
    (fun q => q ∈ ({17, 23} : Finset ℕ)) β
  have hB0 : 0 ≤ ∏ q ∈ L', β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (hLP (hL'mem q hq).1)).le
  have hM0 : 0 ≤ ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (hLP (Finset.mem_of_mem_filter q hq))).le
  have hc50 : (0 : ℚ) ≤ c5 := by linarith [hc5.1]
  have hb70 : (0 : ℚ) ≤ b7 := by linarith [hb7.1]
  have hT : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤
      18 / 17 * (24 / 23 * (138 / 137 * (548 / 547))) * (c5 * (8 / 7) * (24 / 23)) := by
    rw [← hsplit2]
    exact mul_le_mul hA hBp hB0 (by norm_num)
  have hLb : ∏ q ∈ L, β q ≤
      18 / 17 * (24 / 23 * (138 / 137 * (548 / 547))) * (c5 * (8 / 7) * (24 / 23)) *
        (1 * b7 * (32 / 30) * (128 / 126) * (2048 / 2047)) := by
    rw [← hsplit]
    exact mul_le_mul hT hM hM0
      (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hc50 (by norm_num)) (by norm_num)))
  have hLb2 : ∏ q ∈ L, β q ≤
      18 / 17 * (24 / 23 * (138 / 137 * (548 / 547))) * (8 / 7 * (24 / 23)) *
        (32 / 30 * (128 / 126) * (2048 / 2047)) * (4 / 3) := by
    refine hLb.trans ?_
    have e : (18 : ℚ) / 17 * (24 / 23 * (138 / 137 * (548 / 547))) * (c5 * (8 / 7) * (24 / 23)) *
        (1 * b7 * (32 / 30) * (128 / 126) * (2048 / 2047)) =
        18 / 17 * (24 / 23 * (138 / 137 * (548 / 547))) * (8 / 7 * (24 / 23)) *
        (32 / 30 * (128 / 126) * (2048 / 2047)) * (b7 * c5) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hbc (by norm_num)
  have hL0 : 0 ≤ ∏ q ∈ L, β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (hLP hq)).le
  have he : (1 : ℚ) + 1 / 2 ^ m ≤ 1 + 1 / 2 ^ 12 := by
    have : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 12 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
    linarith
  have hk : (((1 + 3 ^ 7 : ℕ) : ℚ)) / ((3 ^ 7 : ℕ) : ℚ) = 2188 / 2187 := by norm_num
  rw [hk] at hmain
  have hfin : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ q ∈ L, β q ≤
      (1 + 1 / 2 ^ 12) * (2188 / 2187) *
        (18 / 17 * (24 / 23 * (138 / 137 * (548 / 547))) * (8 / 7 * (24 / 23)) *
        (32 / 30 * (128 / 126) * (2048 / 2047)) * (4 / 3)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right he (by norm_num)) hLb2 hL0 (by norm_num)
  have hnum : (1 + 1 / (2 : ℚ) ^ 12) * (2188 / 2187) *
        (18 / 17 * (24 / 23 * (138 / 137 * (548 / 547))) * (8 / 7 * (24 / 23)) *
        (32 / 30 * (128 / 126) * (2048 / 2047)) * (4 / 3)) < 2 := by
    norm_num
  linarith

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R2.H1 := by
  intro h1 h2 n hn hiff he h64 hmod
  have hm12 : 12 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt2 : ¬ 2 ≤ n.factorization r := fun htwo =>
      hr3 ((hiff r).mp ⟨hpr, hr2, (hpr.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    omega
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by rw [he]; decide), hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by norm_num) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) with hP_def
  have hP_eq : P = (n.primeFactors.erase 2).erase 3 := by
    ext x
    simp [hP_def, Finset.mem_erase, and_comm]
  have h3P : 3 ∉ P := by
    rw [hP_eq]
    exact fun h => (Finset.mem_erase.mp h).1 rfl
  have memP_iff_dvd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → (p ∈ P ↔ p ∣ n) := by
    intro p hpp hp2 hp3
    rw [hP_eq, Finset.mem_erase, Finset.mem_erase, Nat.mem_primeFactors]
    exact ⟨fun ⟨_, _, _, hdn, _⟩ => hdn, fun hdn => ⟨hp3, hp2, hpp, hdn, hn0⟩⟩
  have key : (7 ∉ P ∨ 5 ∉ P) → False := core hP h3P E hm12 hmod
  have h7 : 7 ∣ n := by
    by_contra h
    exact key (Or.inl fun hmem =>
      h ((memP_iff_dvd 7 (by norm_num) (by norm_num) (by norm_num)).mp hmem))
  have h5 : 5 ∣ n := by
    by_contra h
    exact key (Or.inr fun hmem =>
      h ((memP_iff_dvd 5 (by norm_num) (by norm_num) (by norm_num)).mp hmem))
  by_cases h13 : 13 ∣ n
  · exact h1 n hn hiff he h64 hmod h5 h7 h13
  · exact h2 n hn hiff he h64 hmod h5 h7 h13

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1
