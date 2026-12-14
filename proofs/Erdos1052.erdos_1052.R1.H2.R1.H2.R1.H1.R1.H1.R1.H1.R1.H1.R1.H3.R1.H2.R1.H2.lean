import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2:
-- the thick 607 family with a = 16 mod 32, 65537 a repeated prime with exponent 16 mod 32, 4365089 a
-- repeated prime with exponent 4 mod 8, and 87121 a repeated prime with exponent 64 mod 128.  The reduction
-- derived 6529 in S, 58689313 in S and |S| <= 7 for this class.  The class is empty: the product formula
-- forces three further repeated primes, so S has at least eight members.
--   13203457 divides 87121^64 + 1, and 17 divides 13203457 + 1;
--   38899171806337 divides 65537^16 + 1, and 23 divides 38899171806337 + 1;
--   731762088686190817 divides 65537^16 + 1, and 131 divides 731762088686190817 + 1.
-- A simple prime q of n passes every odd prime of 1 + q to n, and 17, 23, 131 are not among the primes of n
-- below 2100, so each of the three primes is repeated (lemma mem_forced_repeated of the reduction file).
-- Together with 65537, 4365089, 87121, 6529, 58689313 that is eight members of S, against |S| <= 7.

namespace S34E1052Card8

-- The modular power certificate and the Lucas certificates below are copied from the merged reduction file
-- Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2 (namespaces Unitary607Modular and
-- Unitary607Primes), which is a sibling reduction and so cannot be imported here.

theorem power_correct (m a k e : ℕ) (he : e < 2^k) :
    ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m) (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % m) k e) : ZMod m) = (a : ZMod m)^e := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h]
  | succ k ih =>
    have half : e/2 < 2^k := by rw [pow_succ] at he; omega
    have tail := ih (e/2) half
    by_cases parity : e%2 = 0
    · have de : e/2*2=e := by omega
      simp only [parity, if_true, mul_one, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, de]
    · have de : e/2*2+1=e := by omega
      simp only [parity, if_false, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, ← pow_succ, de]

theorem power_cert {m a k e v : ℕ} (hk : e < 2^k) (hv : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m) (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % m) k e) = v) :
    (a : ZMod m)^e = (v : ZMod m) := by
  rw [← power_correct m a k e hk, hv]

theorem powerNe {m a k e v : ℕ} (hk : e < 2^k) (hv : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m) (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % m) k e) = v)
    (hn : (v : ZMod m) ≠ 1) : (a : ZMod m)^e ≠ 1 := by
  rwa [power_cert hk hv]

theorem lucasList {p a : ℕ} (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun f => f.1 ^ f.2)).prod = p - 1)
    (hp : ∀ f ∈ fs, Nat.Prime f.1) (ha : (a : ZMod p) ^ (p - 1) = 1)
    (hb : ∀ f ∈ fs, (a : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) ha
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v, hv, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq hq (hp f hf)).mp (hq.dvd_of_dvd_pow hd)
  simpa only [eq] using hb f hf

theorem prime_41609 : Nat.Prime 41609 := by norm_num

theorem prime_332873 : Nat.Prime 332873 := by norm_num

theorem prime_6657461 : Nat.Prime 6657461 := by norm_num

set_option maxRecDepth 2048 in
theorem prime_33766642193 : Nat.Prime 33766642193 := by
  apply lucasList (a := 3) [(2, 4), (317, 1), (6657461, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_6657461
  · exact power_cert (k := 35) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 34) (v := 33766642192) (by decide) (by decide) (by decide)
    · exact powerNe (k := 27) (v := 11945255704) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 2318798926) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_38899171806337 : Nat.Prime 38899171806337 := by
  apply lucasList (a := 5) [(2, 7), (3, 2), (33766642193, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_33766642193
  · exact power_cert (k := 46) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 45) (v := 38899171806336) (by decide) (by decide) (by decide)
    · exact powerNe (k := 44) (v := 38299027378165) (by decide) (by decide) (by decide)
    · exact powerNe (k := 11) (v := 2226109530862) (by decide) (by decide) (by decide)

theorem prime_16693 : Nat.Prime 16693 := by norm_num

set_option maxRecDepth 2048 in
theorem prime_29416339 : Nat.Prime 29416339 := by
  apply lucasList (a := 3) [(2, 1), (3, 3), (7, 1), (59, 1), (1319, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 25) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 24) (v := 29416338) (by decide) (by decide) (by decide)
    · exact powerNe (k := 24) (v := 5047549) (by decide) (by decide) (by decide)
    · exact powerNe (k := 23) (v := 25346929) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 20660007) (by decide) (by decide) (by decide)
    · exact powerNe (k := 15) (v := 6582334) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_731762088686190817 : Nat.Prime 731762088686190817 := by
  apply lucasList (a := 5) [(2, 5), (3, 1), (19, 2), (43, 1), (16693, 1), (29416339, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_16693
    · exact prime_29416339
  · exact power_cert (k := 60) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 59) (v := 731762088686190816) (by decide) (by decide) (by decide)
    · exact powerNe (k := 58) (v := 394381745381099409) (by decide) (by decide) (by decide)
    · exact powerNe (k := 56) (v := 447748476139752048) (by decide) (by decide) (by decide)
    · exact powerNe (k := 54) (v := 241165761140313619) (by decide) (by decide) (by decide)
    · exact powerNe (k := 46) (v := 266737596360658362) (by decide) (by decide) (by decide)
    · exact powerNe (k := 35) (v := 687603439277763110) (by decide) (by decide) (by decide)

-- q divides p^k + 1, read in ZMod q (the form mem_forced_repeated asks for).
theorem zmod_of_dvd {p k q : ℕ} (h : q ∣ p ^ k + 1) : (p : ZMod q) ^ k + 1 = 0 := by
  have h0 := (ZMod.natCast_eq_zero_iff (p ^ k + 1) q).mpr h
  push_cast at h0
  exact h0

theorem prime_13203457 : Nat.Prime 13203457 := by norm_num

theorem dvd_13203457 : 13203457 ∣ 87121 ^ 64 + 1 := by decide +kernel

theorem dvd_38899171806337 : 38899171806337 ∣ 65537 ^ 16 + 1 := by decide +kernel

theorem dvd_731762088686190817 : 731762088686190817 ∣ 65537 ^ 16 + 1 := by decide +kernel

theorem card_eight : 8 ≤ ({65537, 4365089, 87121, 6529, 58689313, 13203457, 38899171806337,
    731762088686190817} : Finset ℕ).card := by decide +kernel

-- 13203457 divides 87121^64 + 1 and 17 divides 13203457 + 1.
theorem mem_13203457 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h87 : 87121 ∈ S) (he : n.factorization 87121 % 128 = 64) : 13203457 ∈ S :=
  Erdos1052V87121.mem_forced_repeated (k := 64) (r := 17) h hS hs h87 he
    prime_13203457 (by decide) (zmod_of_dvd dvd_13203457)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

-- 38899171806337 divides 65537^16 + 1 and 23 divides 38899171806337 + 1.
theorem mem_38899171806337 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h65 : 65537 ∈ S) (he : n.factorization 65537 % 32 = 16) : 38899171806337 ∈ S :=
  Erdos1052V87121.mem_forced_repeated (k := 16) (r := 23) h hS hs h65 he
    prime_38899171806337 (by decide) (zmod_of_dvd dvd_38899171806337)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

-- 731762088686190817 divides 65537^16 + 1 and 131 divides 731762088686190817 + 1.
theorem mem_731762088686190817 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h65 : 65537 ∈ S) (he : n.factorization 65537 % 32 = 16) : 731762088686190817 ∈ S :=
  Erdos1052V87121.mem_forced_repeated (k := 16) (r := 131) h hS hs h65 he
    prime_731762088686190817 (by decide) (zmod_of_dvd dvd_731762088686190817)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

end S34E1052Card8

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro j
  refine ⟨0, ?_⟩
  intro n h hn S hS hz hp ha4 h3 h5 h7 h19 hN ha16 ha64 h31 hall h223 h607
    ha80 hna3 hna7 hlower hcard ha32 h65 j₁ hEq hj₂ hJ h65e h43 hcase h43e h87 he
    he64 h6529 h586 hcard7 hb4 hb32 hb64 hb128
  exfalso
  have h65S : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num, by decide, h65⟩
  have hA : 13203457 ∈ S := S34E1052Card8.mem_13203457 h hS hall h87 he64
  have hB : 38899171806337 ∈ S := S34E1052Card8.mem_38899171806337 h hS hall h65S h65e
  have hC : 731762088686190817 ∈ S := S34E1052Card8.mem_731762088686190817 h hS hall h65S h65e
  have hsub : ({65537, 4365089, 87121, 6529, 58689313, 13203457, 38899171806337,
      731762088686190817} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h65S, h43, h87, h6529, h586, hA, hB, hC⟩
  have h8 : 8 ≤ S.card := S34E1052Card8.card_eight.trans (Finset.card_le_card hsub)
  exact absurd (h8.trans hcard7) (by decide)
