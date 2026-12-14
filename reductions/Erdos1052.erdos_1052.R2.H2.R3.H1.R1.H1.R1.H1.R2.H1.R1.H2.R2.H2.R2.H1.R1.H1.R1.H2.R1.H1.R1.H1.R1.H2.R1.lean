import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# The two Mersenne exponents are ≡ 1 mod 1260

This is H2 of the two-Mersenne fork with explicit bottom in the prime exponents k < l.
Proved here (`exps1260`): the six-congruence condition gives P ∣ 2^l - 2^(l-k) - 1 for
P = 5, 11, 13, 19, 29. Reducing exponents mod the order of 2 (4, 10, 12, 18, 28) and checking
the finitely many residue pairs by `decide`, together with k, l prime > 7 (so not divisible
by 2, 3, 5, 7), forces l ≡ k ≡ 1 modulo 4, 10, 18 and 28, hence modulo 1260. Then split k mod 2520:
* H1: k ≡ 1 (mod 2520).
* H2: k ≡ 1261 (mod 2520).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open scoped BigOperators Classical

/-- Two-Mersenne fork with l ≡ 1 mod 1260 and k ≡ 1 mod 2520. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ s+29-k < j ∧ j.Prime ∧ 31 ≤ j) ∧
          k.Prime ∧ s + 29 < 2*k ∧ ∃ p ∈ (2^k*o+1).primeFactors, 1 + p = 2^k ∧
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card = 2 ∧
            ∃ l : ℕ, l.Prime ∧ k < l ∧ l ≤ 2*k ∧ (o:ℤ) = 2^l - 2^(l-k) - 1 ∧
            k % 4 = 1 ∧ l % 8 = 5 ∧
            l % 1260 = 1 ∧ k % 2520 = 1)).card ≤ K

/-- Two-Mersenne fork with l ≡ 1 mod 1260 and k ≡ 1261 mod 2520. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ s+29-k < j ∧ j.Prime ∧ 31 ≤ j) ∧
          k.Prime ∧ s + 29 < 2*k ∧ ∃ p ∈ (2^k*o+1).primeFactors, 1 + p = 2^k ∧
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card = 2 ∧
            ∃ l : ℕ, l.Prime ∧ k < l ∧ l ≤ 2*k ∧ (o:ℤ) = 2^l - 2^(l-k) - 1 ∧
            k % 4 = 1 ∧ l % 8 = 5 ∧
            l % 1260 = 1 ∧ k % 2520 = 1261)).card ≤ K


theorem pow2_5 (n : ℕ) : (2:ZMod 5)^n = 2^(n%4) := by
  have h1 : (2:ZMod 5)^4 = 1 := by decide
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, h1, one_pow, one_mul]

theorem tab_5 : ∀ a : Fin 4, ∀ b : Fin 4, (2:ZMod 5)^(a:ℕ) - 2^(b:ℕ) - 1 = 0 →
    ((a:ℕ), (b:ℕ)) ∈ ([(1, 0), (2, 3), (3, 1)] : List (ℕ × ℕ)) := by
  decide +kernel

theorem res_5 {k l m : ℕ} (hlm : l = k + m) (l2 : ¬ 2 ∣ l) (k2 : ¬ 2 ∣ k)
    (h : (5:ℤ) ∣ 2^l - 2^m - 1) : l % 4 = 1 ∧ k % 4 = 1 := by
  have hz : ((2^l - 2^m - 1 : ℤ) : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h
  push_cast at hz
  rw [pow2_5 l, pow2_5 m] at hz
  have s := tab_5 ⟨l % 4, Nat.mod_lt _ (by norm_num)⟩ ⟨m % 4, Nat.mod_lt _ (by norm_num)⟩ hz
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at s
  rcases s with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem pow2_11 (n : ℕ) : (2:ZMod 11)^n = 2^(n%10) := by
  have h1 : (2:ZMod 11)^10 = 1 := by decide
  conv_lhs => rw [← Nat.div_add_mod n 10, pow_add, pow_mul, h1, one_pow, one_mul]

theorem tab_11 : ∀ a : Fin 10, ∀ b : Fin 10, (2:ZMod 11)^(a:ℕ) - 2^(b:ℕ) - 1 = 0 →
    ((a:ℕ), (b:ℕ)) ∈ ([(1, 0), (2, 8), (3, 7), (4, 2), (5, 6), (6, 3), (7, 9), (8, 1), (9, 4)] : List (ℕ × ℕ)) := by
  decide +kernel

theorem res_11 {k l m : ℕ} (hlm : l = k + m) (l2 : ¬ 2 ∣ l) (k2 : ¬ 2 ∣ k) (l5 : ¬ 5 ∣ l) (k5 : ¬ 5 ∣ k)
    (h : (11:ℤ) ∣ 2^l - 2^m - 1) : l % 10 = 1 ∧ k % 10 = 1 := by
  have hz : ((2^l - 2^m - 1 : ℤ) : ZMod 11) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr h
  push_cast at hz
  rw [pow2_11 l, pow2_11 m] at hz
  have s := tab_11 ⟨l % 10, Nat.mod_lt _ (by norm_num)⟩ ⟨m % 10, Nat.mod_lt _ (by norm_num)⟩ hz
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at s
  rcases s with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem pow2_13 (n : ℕ) : (2:ZMod 13)^n = 2^(n%12) := by
  have h1 : (2:ZMod 13)^12 = 1 := by decide
  conv_lhs => rw [← Nat.div_add_mod n 12, pow_add, pow_mul, h1, one_pow, one_mul]

theorem tab_13 : ∀ a : Fin 12, ∀ b : Fin 12, (2:ZMod 13)^(a:ℕ) - 2^(b:ℕ) - 1 = 0 →
    ((a:ℕ), (b:ℕ)) ∈ ([(1, 0), (2, 4), (3, 11), (4, 1), (5, 9), (6, 7), (7, 10), (8, 3), (9, 2), (10, 8), (11, 5)] : List (ℕ × ℕ)) := by
  decide +kernel

theorem res_13 {k l m : ℕ} (hlm : l = k + m) (r4 : l % 4 = 1 ∧ k % 4 = 1) (l3 : ¬ 3 ∣ l) (k3 : ¬ 3 ∣ k)
    (h : (13:ℤ) ∣ 2^l - 2^m - 1) : l % 12 = 1 ∧ k % 12 = 1 := by
  have hz : ((2^l - 2^m - 1 : ℤ) : ZMod 13) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr h
  push_cast at hz
  rw [pow2_13 l, pow2_13 m] at hz
  have s := tab_13 ⟨l % 12, Nat.mod_lt _ (by norm_num)⟩ ⟨m % 12, Nat.mod_lt _ (by norm_num)⟩ hz
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at s
  rcases s with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem pow2_19 (n : ℕ) : (2:ZMod 19)^n = 2^(n%18) := by
  have h1 : (2:ZMod 19)^18 = 1 := by decide
  conv_lhs => rw [← Nat.div_add_mod n 18, pow_add, pow_mul, h1, one_pow, one_mul]

theorem tab_19 : ∀ a : Fin 18, ∀ b : Fin 18, (2:ZMod 19)^(a:ℕ) - 2^(b:ℕ) - 1 = 0 →
    ((a:ℕ), (b:ℕ)) ∈ ([(1, 0), (2, 13), (3, 6), (4, 11), (5, 15), (6, 14), (7, 5), (8, 3), (9, 10), (10, 4), (11, 7), (12, 17), (13, 1), (14, 16), (15, 12), (16, 2), (17, 8)] : List (ℕ × ℕ)) := by
  decide +kernel

theorem res_19 {k l m : ℕ} (hlm : l = k + m) (l2 : ¬ 2 ∣ l) (k2 : ¬ 2 ∣ k) (l3 : ¬ 3 ∣ l) (k3 : ¬ 3 ∣ k)
    (h : (19:ℤ) ∣ 2^l - 2^m - 1) : l % 18 = 1 ∧ k % 18 = 1 := by
  have hz : ((2^l - 2^m - 1 : ℤ) : ZMod 19) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mpr h
  push_cast at hz
  rw [pow2_19 l, pow2_19 m] at hz
  have s := tab_19 ⟨l % 18, Nat.mod_lt _ (by norm_num)⟩ ⟨m % 18, Nat.mod_lt _ (by norm_num)⟩ hz
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at s
  rcases s with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem pow2_29 (n : ℕ) : (2:ZMod 29)^n = 2^(n%28) := by
  have h1 : (2:ZMod 29)^28 = 1 := by decide
  conv_lhs => rw [← Nat.div_add_mod n 28, pow_add, pow_mul, h1, one_pow, one_mul]

theorem tab_29 : ∀ a : Fin 28, ∀ b : Fin 28, (a:ℕ) % 4 = 1 → (b:ℕ) % 4 = 0 →
    (2:ZMod 29)^(a:ℕ) - 2^(b:ℕ) - 1 = 0 →
    ((a:ℕ), (b:ℕ)) ∈ ([(1, 0), (17, 24), (21, 4)] : List (ℕ × ℕ)) := by
  decide +kernel

theorem res_29 {k l m : ℕ} (hlm : l = k + m) (r4 : l % 4 = 1 ∧ k % 4 = 1) (l7 : ¬ 7 ∣ l) (k7 : ¬ 7 ∣ k)
    (h : (29:ℤ) ∣ 2^l - 2^m - 1) : l % 28 = 1 ∧ k % 28 = 1 := by
  have hz : ((2^l - 2^m - 1 : ℤ) : ZMod 29) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mpr h
  push_cast at hz
  rw [pow2_29 l, pow2_29 m] at hz
  have s := tab_29 ⟨l % 28, Nat.mod_lt _ (by norm_num)⟩ ⟨m % 28, Nat.mod_lt _ (by norm_num)⟩
    (by simp only; omega) (by simp only; omega) hz
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at s
  rcases s with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem crt1260 (x : ℕ) (a4 : x % 4 = 1) (a10 : x % 10 = 1) (a18 : x % 18 = 1) (a28 : x % 28 = 1) :
    x % 1260 = 1 := by
  have d4 : 4 ∣ x - 1 := by omega
  have d5 : 5 ∣ x - 1 := by omega
  have d9 : 9 ∣ x - 1 := by omega
  have d7 : 7 ∣ x - 1 := by omega
  have d36 : 36 ∣ x - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d4 d9
  have d180 : 180 ∣ x - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d36 d5
  have d1260 : 1260 ∣ x - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d180 d7
  omega

theorem nd_of_prime {p l : ℕ} (pp : p.Prime) (lp : l.Prime) (hl : p < l) : ¬ p ∣ l := by
  intro h
  have := (Nat.prime_dvd_prime_iff_eq pp lp).mp h
  omega

set_option maxHeartbeats 1000000 in
theorem exps1260 {k l : ℕ} (lp : l.Prime) (kp : k.Prime) (k7 : 7 < k) (hkl : k < l)
    (h5 : (5:ℤ) ∣ 2^l - 2^(l-k) - 1) (h11 : (11:ℤ) ∣ 2^l - 2^(l-k) - 1)
    (h13 : (13:ℤ) ∣ 2^l - 2^(l-k) - 1) (h19 : (19:ℤ) ∣ 2^l - 2^(l-k) - 1)
    (h29 : (29:ℤ) ∣ 2^l - 2^(l-k) - 1) : l % 1260 = 1 ∧ k % 1260 = 1 := by
  have l2 := nd_of_prime Nat.prime_two lp (by omega)
  have k2 := nd_of_prime Nat.prime_two kp (by omega)
  have l3 := nd_of_prime Nat.prime_three lp (by omega)
  have k3 := nd_of_prime Nat.prime_three kp (by omega)
  have l5 := nd_of_prime Nat.prime_five lp (by omega)
  have k5 := nd_of_prime Nat.prime_five kp (by omega)
  have l7 := nd_of_prime (by norm_num : (7:ℕ).Prime) lp (by omega)
  have k7 := nd_of_prime (by norm_num : (7:ℕ).Prime) kp (by omega)
  have hlm : l = k + (l - k) := by omega
  have r4 := res_5 hlm l2 k2 h5
  have r10 := res_11 hlm l2 k2 l5 k5 h11
  have r12 := res_13 hlm r4 l3 k3 h13
  have r18 := res_19 hlm l2 k2 l3 k3 h19
  have r28 := res_29 hlm r4 l7 k7 h29
  clear h5 h11 h13 h19 h29 l2 k2 l3 k3 l5 k5 l7 k7 hlm
  exact ⟨crt1260 l r4.1 r10.1 r18.1 r28.1, crt1260 k r4.2 r10.2 r18.2 r28.2⟩

theorem dvdO {P o : ℕ} {E : ℤ} (d : P ∣ o) (ho : (o:ℤ) = E) : (P:ℤ) ∣ E :=
  ho ▸ Int.natCast_dvd_natCast.mpr d

theorem dvdY {P m j : ℕ} {Y : ℤ} (pp : P.Prime) (p2 : P ≠ 2) (d : P ∣ m)
    (hm : (m:ℤ) = 2^j * Y) : (P:ℤ) ∣ Y := by
  have d' : (P:ℤ) ∣ 2^j * Y := hm ▸ Int.natCast_dvd_natCast.mpr d
  have pz : Prime (P:ℤ) := Nat.prime_iff_prime_int.mp pp
  rcases pz.dvd_or_dvd d' with h | h
  · exfalso
    have h2 : (P:ℤ) ∣ ((2:ℕ):ℤ) := pz.dvd_of_dvd_pow h
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h2))
  · exact h

theorem k7_of {s t k : ℕ} (hs : t - 27 ≤ s) (ht : 28 ≤ t) (ord : s + 29 < 2*k) : 7 < k := by
  omega

theorem split2520 {k : ℕ} (r : k % 1260 = 1) : k % 2520 = 1 ∨ k % 2520 = 1261 := by
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨M₁, K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨M₂, K₂, hK₂⟩ := h2 c hc hpow
  let M := max M₁ M₂
  refine ⟨M, K₁ + K₂, ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize hK₁ a S ha ht card box hp bal
  specialize hK₂ a S ha ht card box hp bal
  set t := a.factorization 2 with ht_def
  let F := 2^(2^t)+1
  let A₁ := S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₁) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M₁ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ s+29-k < j ∧ j.Prime ∧ 31 ≤ j) ∧
          k.Prime ∧ s + 29 < 2*k ∧ ∃ p ∈ (2^k*o+1).primeFactors, 1 + p = 2^k ∧
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card = 2 ∧
            ∃ l : ℕ, l.Prime ∧ k < l ∧ l ≤ 2*k ∧ (o:ℤ) = 2^l - 2^(l-k) - 1 ∧
            k % 4 = 1 ∧ l % 8 = 5 ∧
            l % 1260 = 1 ∧ k % 2520 = 1)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₂) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ s+29-k < j ∧ j.Prime ∧ 31 ≤ j) ∧
          k.Prime ∧ s + 29 < 2*k ∧ ∃ p ∈ (2^k*o+1).primeFactors, 1 + p = 2^k ∧
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card = 2 ∧
            ∃ l : ℕ, l.Prime ∧ k < l ∧ l ≤ 2*k ∧ (o:ℤ) = 2^l - 2^(l-k) - 1 ∧
            k % 4 = 1 ∧ l % 8 = 5 ∧
            l % 1260 = 1 ∧ k % 2520 = 1261)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  have z1 : max c M₁ ≤ max c M := max_le_max_left c (le_max_left M₁ M₂)
  have z2 : max c M₂ ≤ max c M := max_le_max_left c (le_max_right M₁ M₂)
  have m1 : max 29 (max c M₁) ≤ max 29 (max c M) := max_le_max_left 29 z1
  have m2 : max 29 (max c M₂) ≤ max 29 (max c M) := max_le_max_left 29 z2
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ s+29-k < j ∧ j.Prime ∧ 31 ≤ j) ∧
          k.Prime ∧ s + 29 < 2*k ∧ ∃ p ∈ (2^k*o+1).primeFactors, 1 + p = 2^k ∧
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card = 2 ∧
            ∃ l : ℕ, l.Prime ∧ k < l ∧ l ≤ 2*k ∧ (o:ℤ) = 2^l - 2^(l-k) - 1 ∧
            k % 4 = 1 ∧ l % 8 = 5) ⊆ A₁ ∪ A₂ := by
    intro q qh
    obtain ⟨qs, qf, s, o, k, oodd, qo, hs, hlt, six, k1, ks, above, np, sf, fork, hall, mrs, kp, ord, p0, p0f, e0, der, hc2, l, lp, lt, rel, ho, q4, q8⟩ := Finset.mem_filter.mp qh
    have h5 : (5:ℤ) ∣ 2^l - 2^(l-k) - 1 := by exact_mod_cast dvdO (six 5 (by simp)) ho
    have h11 : (11:ℤ) ∣ 2^l - 2^(l-k) - 1 := by exact_mod_cast dvdO (six 11 (by simp)) ho
    have h13 : (13:ℤ) ∣ 2^l - 2^(l-k) - 1 := by exact_mod_cast dvdO (six 13 (by simp)) ho
    have h19 : (19:ℤ) ∣ 2^l - 2^(l-k) - 1 := by exact_mod_cast dvdO (six 19 (by simp)) ho
    have h29 : (29:ℤ) ∣ 2^l - 2^(l-k) - 1 := by exact_mod_cast dvdO (six 29 (by simp)) ho
    have k7 : 7 < k := k7_of hs ht ord
    obtain ⟨r1, r2⟩ := exps1260 lp kp k7 lt h5 h11 h13 h19 h29
    rcases split2520 r2 with g | g
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m1.trans_lt hlt, six, k1, ks, above, np, sf,
          fun p pf => ⟨z1.trans_lt (fork p pf).1, (fork p pf).2⟩, hall, mrs, kp, ord, p0, p0f, e0, der, hc2, l, lp, lt, rel, ho, q4, q8, r1, g⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m2.trans_lt hlt, six, k1, ks, above, np, sf,
          fun p pf => ⟨z2.trans_lt (fork p pf).1, (fork p pf).2⟩, hall, mrs, kp, ord, p0, p0f, e0, der, hc2, l, lp, lt, rel, ho, q4, q8, r1, g⟩
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
