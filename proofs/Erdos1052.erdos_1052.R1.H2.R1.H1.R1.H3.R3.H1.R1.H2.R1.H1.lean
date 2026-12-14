import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H2_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H1.R1.H2.R1.H1`:
For a unitary perfect number `n` whose repeated odd prime factors are `{5, r}`, with all simple odd
primes `≢ 2 (mod 3)`, `padicValNat 2 n % 6 = 5`, and `¬ 5 ∣ 2 ^ padicValNat 2 n + 1`:
1. Using `primitiveWitness`, `padicValNat 2 n` has a unique prime factor `p ≡ 2 (mod 3)` (which
   occurs to the first power), `r ≡ 2 (mod 3)`, `orderOf (-2 : ZMod r) = p`, and every prime factor
   of `u = padicValNat 2 n / p` satisfies `q ≡ 1 (mod 3)`.
2. When every prime factor of `padicValNat 2 n` is `< 61`, chasing the simple `1 mod 3` factors of
   `2^p + 1` eliminates `p ∈ {29, 41, 47, 53, 59}` and chasing `2^d + 1` and `2^(p*d) + 1` eliminates
   every `d ∈ {7, 13, 19, 31, 37, 43}`, forcing `u = 1` and `(a, r) ∈ {(5, 11), (11, 683),
   (17, 43691), (23, 2796203)}`.
-/

namespace ProofR3H1R1H2R1H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModAux fuel b (e / 2) m
      let s := h * h % m
      if e % 2 = 0 then s else s * b % m

private def powMod (b e m : ℕ) : ℕ := powModAux 64 b e m

private lemma powModAux_lt (fuel b e m : ℕ) (hm : 0 < m) : powModAux fuel b e m < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ f =>
    dsimp [powModAux]
    split_ifs <;> exact Nat.mod_lt _ hm

private lemma powMod_lt (b e m : ℕ) (hm : 0 < m) : powMod b e m < m :=
  powModAux_lt 64 b e m hm

private lemma powModAux_eq_zmod (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    ((powModAux fuel b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have h0 : e = 0 := by simp at he; omega
    subst h0; simp [powModAux]
  | succ f ih =>
    dsimp [powModAux]
    split_ifs with h0 hev
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      have hrec := ih (e / 2) hlt
      rw [ZMod.natCast_mod, Nat.cast_mul, hrec, ← pow_add]
      congr 1; omega
    · have hlt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      have hrec := ih (e / 2) hlt
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hrec, ← pow_add, ← pow_succ]
      congr 1; omega

private lemma powMod_eq_zmod (b e m : ℕ) (he : e < 2 ^ 64) :
    ((powMod b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e :=
  powModAux_eq_zmod 64 b e m he

private lemma dvd_two_pow_add_one_of_powMod {m e : ℕ} (hm : 0 < m) (he : e < 2 ^ 64)
    (h : powMod 2 e m = m - 1) : m ∣ 2 ^ e + 1 := by
  apply (ZMod.natCast_eq_zero_iff (2 ^ e + 1) m).mp
  push_cast
  have hcast : ((2 : ℕ) : ZMod m) ^ e = (2 : ZMod m) ^ e := by norm_cast
  rw [← hcast, ← powMod_eq_zmod 2 e m he, h]
  have h1 : ((m - 1 : ℕ) : ZMod m) + (1 : ZMod m) = (m : ZMod m) := by
    have hadd : (((m - 1 + 1 : ℕ) : ZMod m)) = ((m - 1 : ℕ) : ZMod m) + (1 : ZMod m) := by
      push_cast; rfl
    rw [← hadd, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [h1, ZMod.natCast_self]

private lemma dvd_list_prod_mem {q : ℕ} (hq : q.Prime) :
    ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, x.1.Prime) →
      q ∣ (L.map fun x => x.1 ^ x.2).prod → q ∈ L.map Prod.fst
  | [], _, hd => absurd hd hq.not_dvd_one
  | (p, k) :: xs, hpr, hd => by
    simp only [List.map_cons, List.prod_cons, List.mem_cons] at hd ⊢
    rcases hq.dvd_mul.mp hd with h1 | h2
    · left
      have hqp : q ∣ p := hq.dvd_of_dvd_pow h1
      exact (Nat.prime_dvd_prime_iff_eq hq (hpr (p, k) (by simp))).mp hqp
    · right
      exact dvd_list_prod_mem hq xs (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) h2

private lemma prime_by_lucas (p g : ℕ) (L : List (ℕ × ℕ)) (h1 : 1 < p) (hbound : p < 2 ^ 64)
    (hLpr : ∀ x ∈ L, x.1.Prime)
    (hprod_eq : p - 1 = (L.map fun x => x.1 ^ x.2).prod)
    (hp1 : powMod g (p - 1) p = 1)
    (hcheck : (L.map Prod.fst).all (fun q => powMod g ((p - 1) / q) p != 1) = true) : p.Prime := by
  apply lucas_primality p (g : ZMod p)
  · rw [← powMod_eq_zmod g (p - 1) p (by omega), hp1]; simp
  · intro q hq hqd hpow
    have hqmem : q ∈ L.map Prod.fst := dvd_list_prod_mem hq L hLpr (hprod_eq ▸ hqd)
    have hne := (List.all_eq_true.mp hcheck) q hqmem
    rw [bne_iff_ne] at hne
    have hdiv_lt : (p - 1) / q < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [← powMod_eq_zmod g ((p - 1) / q) p hdiv_lt] at hpow
    have hlt : powMod g ((p - 1) / q) p < p := powMod_lt _ _ _ (by omega)
    have heq : ((powMod g ((p - 1) / q) p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hpow
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ p).mp heq
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt h1] at hmod
    exact hne hmod

-- Small and Pratt-certified primes needed for the < 61 elimination
private lemma p_5 : Nat.Prime 5 := by norm_num
private lemma p_11 : Nat.Prime 11 := by norm_num
private lemma p_23 : Nat.Prime 23 := by norm_num
private lemma p_43 : Nat.Prime 43 := by norm_num
private lemma p_59 : Nat.Prime 59 := by norm_num
private lemma p_71 : Nat.Prime 71 := by norm_num
private lemma p_83 : Nat.Prime 83 := by norm_num
private lemma p_107 : Nat.Prime 107 := by norm_num
private lemma p_281 : Nat.Prime 281 := by norm_num
private lemma p_283 : Nat.Prime 283 := by norm_num
private lemma p_683 : Nat.Prime 683 := by norm_num
private lemma p_2003 : Nat.Prime 2003 := by norm_num
private lemma p_2731 : Nat.Prime 2731 := by norm_num
private lemma p_9293 : Nat.Prime 9293 := by norm_num
private lemma p_37171 : Nat.Prime 37171 := by norm_num

private lemma p_43691 : Nat.Prime 43691 := by norm_num

private lemma p_116131 : Nat.Prime 116131 := by norm_num

private lemma p_174763 : Nat.Prime 174763 := by norm_num

private lemma p_2796203 : Nat.Prime 2796203 := by norm_num

private lemma p_2991673 : Nat.Prime 2991673 := by norm_num

private lemma p_3033169 : Nat.Prime 3033169 := by norm_num

private lemma p_25781083 : Nat.Prime 25781083 :=
  prime_by_lucas 25781083 5 [(2, 1), (3, 1), (37, 1), (116131, 1)] (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact p_116131)
    (by decide) (by decide) (by decide)

private lemma p_67254877 : Nat.Prime 67254877 :=
  prime_by_lucas 67254877 2 [(2, 2), (3, 2), (13, 1), (131, 1), (1097, 1)] (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide) (by decide)

private lemma p_715827883 : Nat.Prime 715827883 :=
  prime_by_lucas 715827883 5 [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)] (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide) (by decide)

private lemma p_8831418697 : Nat.Prime 8831418697 :=
  prime_by_lucas 8831418697 15 [(2, 3), (3, 2), (41, 1), (2991673, 1)] (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact p_2991673)
    (by decide) (by decide) (by decide)

private lemma p_2932031007403 : Nat.Prime 2932031007403 :=
  prime_by_lucas 2932031007403 3 [(2, 1), (3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)] (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide +kernel) (by decide +kernel)

private lemma p_28059810762433 : Nat.Prime 28059810762433 :=
  prime_by_lucas 28059810762433 5 [(2, 6), (3, 1), (41, 1), (53, 1), (67254877, 1)] (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact p_67254877)
    (by decide) (by decide +kernel) (by decide +kernel)

private lemma dvd_two_pow_of_odd_dvd {d a : ℕ} (ha : Odd a) (hd : d ∣ a) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨k, hk⟩ := hd
  rw [hk] at ha ⊢
  have hkodd : Odd k := (Nat.odd_mul.mp ha).2
  have h := hkodd.nat_add_dvd_pow_add_pow (2 ^ d) 1
  rwa [one_pow, ← pow_mul] at h

theorem main_proof :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H2_R1.H1 := by
  intro n r hn hS hsimple ha6 hno5
  set a := padicValNat 2 n
  have ha_odd : Odd a := Nat.odd_iff.mpr (by omega)
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  -- Part 1: Unique prime factor p | a with p % 3 = 2, r % 3 = 2, orderOf (-2 : ZMod r) = p, p || a!
  have ha3 : a % 3 = 2 := by omega
  obtain ⟨p, hp, hpa, hp3⟩ := exists_prime_mod3 a ha3
  have hw1 := primitiveWitness hn hS hsimple ha_odd hp hp3 (k := 0) (by simpa using hpa)
  obtain ⟨r0, hr0S, hr03, hr0dvd, hr0ord⟩ := hw1
  have hr0_eq : r0 = r := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr0S
    rcases hr0S with rfl | rfl
    · exact absurd hr0dvd hno5
    · rfl
  rw [hr0_eq] at hr03 hr0dvd hr0ord
  have hr_ord : orderOf (-2 : ZMod r) = p := by simpa using hr0ord
  have hr_info := (hS r).mp (by simp)
  have hrp : r.Prime := hr_info.1
  have hr2 : r ≠ 2 := hr_info.2.1
  have hr_ne5 : r ≠ 5 := fun h => hno5 (h ▸ hr0dvd)
  -- No p^2 | a!
  have hno_psq : ¬ p ^ 2 ∣ a := by
    intro hpsq
    obtain ⟨r2, hr2S, _, hr2dvd, hr2ord⟩ := primitiveWitness hn hS hsimple ha_odd hp hp3 (k := 1) hpsq
    have hr2_eq : r2 = r := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr2S
      rcases hr2S with rfl | rfl
      · exact absurd hr2dvd hno5
      · rfl
    rw [hr2_eq, hr_ord] at hr2ord
    have hp2 : 2 ≤ p := hp.two_le
    rw [show (1 + 1 : ℕ) = 2 by rfl, sq] at hr2ord
    nlinarith
  obtain ⟨u, hu_eq⟩ := hpa
  have hu_mod3 : ∀ q : ℕ, q.Prime → q ∣ u → q % 3 = 1 := by
    intro q hq hqu
    have hqa : q ∣ a := hqu.trans ⟨p, by rw [hu_eq, mul_comm]⟩
    have hqne3 : q ≠ 3 := by
      rintro rfl; obtain ⟨t, ht⟩ := hqa; omega
    have hqne2 : q ≠ 2 := by
      rintro rfl; obtain ⟨t, ht⟩ := hqa; omega
    have hq_not2 : q % 3 ≠ 2 := by
      intro hq3
      obtain ⟨rq, hrqS, _, hrqdvd, hrqord⟩ :=
        primitiveWitness hn hS hsimple ha_odd hq hq3 (k := 0) (by simpa using hqa)
      have hrq_eq : rq = r := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrqS
        rcases hrqS with rfl | rfl
        · exact absurd hrqdvd hno5
        · rfl
      rw [hrq_eq, hr_ord] at hrqord
      have hqp : q = p := by simpa using hrqord.symm
      subst hqp
      obtain ⟨t, ht⟩ := hqu
      exact hno_psq ⟨t, by rw [hu_eq, ht]; ring⟩
    have hqmod3 : q % 3 ≠ 0 := fun h0 => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)
      exact hqne3 this.symm
    omega
  refine ⟨⟨p, u, hp, hp3, hu_eq, hr03, hr_ord, hu_mod3⟩, ?_⟩
  -- Part 2: Classification when every prime factor of a is < 61!
  intro hlt61
  -- Helper A: Any odd prime t ≡ 2 (mod 3) dividing 2^a + 1 equals r!
  have dvd_pow_eq_r : ∀ t : ℕ, t.Prime → t % 3 = 2 → t ∣ 2 ^ a + 1 → t = r := by
    intro t ht ht3 htd
    have ht2 : t ≠ 2 := by rintro rfl; exact absurd htd (by
      have := dvd_pow_self 2 (by omega : a ≠ 0)
      intro h; have := (Nat.dvd_add_right this).mp h; omega)
    have htn : t ∣ n := dvd_of_dvd_two_mul (cop2 ht ht2)
      (dvd_two_mul_of_src hn h2mem (by rwa [fact2_eq, add_comm]))
    have htmem : t ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨ht, htn, hn0⟩
    have htpos := fact_pos htmem
    have htne1 : n.factorization t ≠ 1 := fun h1 => hsimple t htmem ht2 h1 ht3
    have htS : t ∈ ({5, r} : Finset ℕ) :=
      (hS t).mpr ⟨ht, ht2, (ht.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at htS
    rcases htS with rfl | rfl
    · exact absurd htd hno5
    · rfl
  -- Helper B: Any m ≡ 2 (mod 3) with ¬ 5 ∣ m dividing 2^a + 1 is divisible by r!
  have mod3_dvd_pow_r_dvd : ∀ m : ℕ, m % 3 = 2 → ¬ 5 ∣ m → m ∣ 2 ^ a + 1 → r ∣ m := by
    intro m hm3 hm5 hmd
    obtain ⟨t, ht, htm, ht3⟩ := exists_prime_mod3 m hm3
    have htr : t = r := dvd_pow_eq_r t ht ht3 (htm.trans hmd)
    exact htr ▸ htm
  -- Helper C: Any prime q ≡ 1 (mod 3) dividing 2^a + 1 is simple, so for any odd m ∣ q + 1
  -- with m % 3 = 2 and ¬ 5 ∣ m, we have r ∣ m!
  have chase_simple : ∀ q m : ℕ, q.Prime → q % 3 = 1 → q ∣ 2 ^ a + 1 →
      m ∣ q + 1 → m % 2 = 1 → m % 3 = 2 → ¬ 5 ∣ m → r ∣ m := by
    intro q m hq hq1 hqd hm hm2 hm3 hm5
    have hq2 : q ≠ 2 := by omega
    have hqn : q ∣ n := dvd_of_dvd_two_mul (cop2 hq hq2)
      (dvd_two_mul_of_src hn h2mem (by rwa [fact2_eq, add_comm]))
    have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
    have hqpos := fact_pos hqmem
    have hq_notS : q ∉ ({5, r} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by omega, by omega⟩
    have hqfac1 : n.factorization q = 1 := by
      by_contra hne1
      exact hq_notS ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
    have hqsucc : q + 1 ∣ 2 * n :=
      dvd_two_mul_of_src hn hqmem (by rw [hqfac1, pow_one, add_comm])
    obtain ⟨w, hw, hwm, hw3⟩ := exists_prime_mod3 m hm3
    have hw2 : w ≠ 2 := by
      rintro rfl; obtain ⟨k, hk⟩ := hwm; omega
    have hwn : w ∣ n := dvd_of_dvd_two_mul (cop2 hw hw2) ((hwm.trans hm).trans hqsucc)
    have hwmem : w ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hw, hwn, hn0⟩
    have hwpos := fact_pos hwmem
    have hwne1 : n.factorization w ≠ 1 := fun h1 => hsimple w hwmem hw2 h1 hw3
    have hwS : w ∈ ({5, r} : Finset ℕ) :=
      (hS w).mpr ⟨hw, hw2, (hw.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
    rcases hwS with rfl | rfl
    · exact absurd hwm hm5
    · exact hwm
  -- Step 1: Identify p < 61 with p % 6 = 5!
  have hp_lt61 : p < 61 := hlt61 p hp ⟨u, hu_eq⟩
  have hp_odd : p % 2 = 1 := by
    have : p ≠ 2 := by rintro rfl; omega
    exact Nat.odd_iff.mp (hp.odd_of_ne_two this)
  have hp_cases : p = 5 ∨ p = 11 ∨ p = 17 ∨ p = 23 ∨ p = 29 ∨ p = 41 ∨ p = 47 ∨ p = 53 ∨ p = 59 := by
    interval_cases p <;> first | exact absurd hp (by decide) | omega
  -- Helper: from d ∣ a, 2^d + 1 ∣ 2^a + 1
  have h2p_dvd : 2 ^ p + 1 ∣ 2 ^ a + 1 := dvd_two_pow_of_odd_dvd ha_odd ⟨u, hu_eq⟩
  -- Eliminate p ∈ {29, 41, 47, 53, 59} and lock (p, r) for {5, 11, 17, 23}!
  have hpr_four : (p = 5 ∧ r = 11) ∨ (p = 11 ∧ r = 683) ∨
      (p = 17 ∧ r = 43691) ∨ (p = 23 ∧ r = 2796203) := by
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, (dvd_pow_eq_r 11 p_11 (by decide)
        ((by decide : 11 ∣ 2 ^ 5 + 1).trans h2p_dvd)).symm⟩
    · exact Or.inr (Or.inl ⟨rfl, (dvd_pow_eq_r 683 p_683 (by decide)
        ((by decide : 683 ∣ 2 ^ 11 + 1).trans h2p_dvd)).symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, (dvd_pow_eq_r 43691 p_43691 (by decide)
        ((by decide : 43691 ∣ 2 ^ 17 + 1).trans h2p_dvd)).symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, (dvd_pow_eq_r 2796203 p_2796203 (by decide)
        ((by decide : 2796203 ∣ 2 ^ 23 + 1).trans h2p_dvd)).symm⟩))
    · -- p = 29: r = 59, q = 3033169 simple, 303317 ∣ 3033169 + 1 => 59 ∣ 303317!
      have hr59 : r = 59 := (dvd_pow_eq_r 59 p_59 (by decide)
        ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide)).trans h2p_dvd)).symm
      have hdvd := chase_simple 3033169 303317 p_3033169 (by decide)
        ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide)).trans h2p_dvd)
        (by decide) (by decide) (by decide) (by decide)
      rw [hr59] at hdvd; exact absurd hdvd (by decide)
    · -- p = 41: r = 83, q = 8831418697 simple, 23 ∣ q + 1 => 83 ∣ 23!
      have hr83 : r = 83 := (dvd_pow_eq_r 83 p_83 (by decide)
        ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide)).trans h2p_dvd)).symm
      have hdvd := chase_simple 8831418697 23 p_8831418697 (by decide)
        ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide)).trans h2p_dvd)
        (by decide) (by decide) (by decide) (by decide)
      rw [hr83] at hdvd; exact absurd hdvd (by decide)
    · -- p = 47: q = 283 simple, 71 ∣ 283 + 1 => r ∣ 71 => r = 71, contradicting ord(-2 mod 71) = 47!
      have hdvd := chase_simple 283 71 p_283 (by decide)
        ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide)).trans h2p_dvd)
        (by decide) (by decide) (by decide) (by decide)
      have hr71 : r = 71 := (Nat.prime_dvd_prime_iff_eq hrp p_71).mp hdvd
      rw [hr71] at hr_ord
      have hbad : (-2 : ZMod 71) ^ 47 = 1 := by
        rw [← hr_ord]; exact pow_orderOf_eq_one _
      exact absurd hbad (by decide)
    · -- p = 53: r = 107, q = 28059810762433 simple, 11 ∣ q + 1 => 107 ∣ 11!
      have hr107 : r = 107 := (dvd_pow_eq_r 107 p_107 (by decide)
        ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide)).trans h2p_dvd)).symm
      have hdvd := chase_simple 28059810762433 11 p_28059810762433 (by decide)
        ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)
        (by decide) (by decide) (by decide) (by decide)
      rw [hr107] at hdvd; exact absurd hdvd (by decide)
    · -- p = 59: q = 37171 simple, 9293 ∣ 37171 + 1 => r = 9293, contradicting ord(-2 mod 9293) = 59!
      have hdvd := chase_simple 37171 9293 p_37171 (by decide)
        ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide)).trans h2p_dvd)
        (by decide) (by decide) (by decide) (by decide)
      have hr9293 : r = 9293 := (Nat.prime_dvd_prime_iff_eq hrp p_9293).mp hdvd
      rw [hr9293] at hr_ord
      have hbad : (-2 : ZMod 9293) ^ 59 = 1 := by
        rw [← hr_ord]; exact pow_orderOf_eq_one _
      have hpow : ((2 : ℕ) : ZMod 9293) ^ 59 = -1 := by
        have hodd59 : Odd 59 := by decide
        rw [hodd59.neg_pow] at hbad
        have h2 : ((2 : ℕ) : ZMod 9293) = (2 : ZMod 9293) := by norm_num
        rw [h2]
        linear_combination -hbad
      rw [← powMod_eq_zmod 2 59 9293 (by decide)] at hpow
      have hval : powMod 2 59 9293 = 7255 := by decide
      rw [hval] at hpow
      exact absurd hpow (by decide)
  -- Step 2: Prove u = 1 by ruling out every prime factor d | u (d < 61, d % 6 = 1)!
  have hu1 : u = 1 := by
    by_contra hu_ne1
    obtain ⟨d, hd, hdu⟩ := Nat.exists_prime_and_dvd hu_ne1
    have hda : d ∣ a := hdu.trans ⟨p, by rw [hu_eq, mul_comm]⟩
    have hd_lt61 : d < 61 := hlt61 d hd hda
    have hd3 : d % 3 = 1 := hu_mod3 d hd hdu
    have hd_odd : d % 2 = 1 := by
      have : d ≠ 2 := by rintro rfl; omega
      exact Nat.odd_iff.mp (hd.odd_of_ne_two this)
    have hd_cases : d = 7 ∨ d = 13 ∨ d = 19 ∨ d = 31 ∨ d = 37 ∨ d = 43 := by
      interval_cases d <;> first | exact absurd hd (by decide) | omega
    have h2d_dvd : 2 ^ d + 1 ∣ 2 ^ a + 1 := dvd_two_pow_of_odd_dvd ha_odd hda
    have hpd_dvd : p * d ∣ a := by
      obtain ⟨t, ht⟩ := hdu; exact ⟨t, by rw [hu_eq, ht]; ring⟩
    rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · -- d = 7: 43 ∣ 2^7 + 1 => r ∣ 11 => r = 11 => p = 5 => 35 ∣ a => 281 ∣ 2^35 + 1 => r = 281!
      have hr11 : r = 11 := (Nat.prime_dvd_prime_iff_eq hrp p_11).mp
        (chase_simple 43 11 p_43 (by decide) ((by decide : 43 ∣ 2 ^ 7 + 1).trans h2d_dvd)
          (by decide) (by decide) (by decide) (by decide))
      have hp5 : p = 5 := by
        rcases hpr_four with ⟨hp5, _⟩ | ⟨_, hr'⟩ | ⟨_, hr'⟩ | ⟨_, hr'⟩
        · exact hp5
        all_goals omega
      rw [hp5] at hpd_dvd
      have h281 := dvd_pow_eq_r 281 p_281 (by decide)
        ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide)).trans
          (dvd_two_pow_of_odd_dvd ha_odd hpd_dvd))
      omega
    · -- d = 13: 2731 ∣ 2^13 + 1 => r ∣ 683 => r = 683 => p = 11 => 143 ∣ a => 2003 ∣ 2^143 + 1 => r = 2003!
      have hr683 : r = 683 := (Nat.prime_dvd_prime_iff_eq hrp p_683).mp
        (chase_simple 2731 683 p_2731 (by decide) ((by decide : 2731 ∣ 2 ^ 13 + 1).trans h2d_dvd)
          (by decide) (by decide) (by decide) (by decide))
      have hp11 : p = 11 := by
        rcases hpr_four with ⟨_, hr'⟩ | ⟨hp11, _⟩ | ⟨_, hr'⟩ | ⟨_, hr'⟩
        · omega
        · exact hp11
        all_goals omega
      rw [hp11] at hpd_dvd
      have h2003 := dvd_pow_eq_r 2003 p_2003 (by decide)
        ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide)).trans
          (dvd_two_pow_of_odd_dvd ha_odd hpd_dvd))
      omega
    · -- d = 19: 174763 ∣ 2^19 + 1 => r = 43691 => p = 17 => 323 ∣ a => 17795830908608814443 ∣ 2^323 + 1!
      have hr43691 : r = 43691 := (Nat.prime_dvd_prime_iff_eq hrp p_43691).mp
        (chase_simple 174763 43691 p_174763 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide)).trans h2d_dvd)
          (by decide) (by decide) (by decide) (by decide))
      have hp17 : p = 17 := by
        rcases hpr_four with ⟨_, hr'⟩ | ⟨_, hr'⟩ | ⟨hp17, _⟩ | ⟨_, hr'⟩
        · omega
        · omega
        · exact hp17
        · omega
      rw [hp17] at hpd_dvd
      have hM := mod3_dvd_pow_r_dvd 17795830908608814443 (by decide) (by decide)
        ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans
          (dvd_two_pow_of_odd_dvd ha_odd hpd_dvd))
      rw [hr43691] at hM; exact absurd hM (by decide)
    · -- d = 31: 715827883 ∣ 2^31 + 1 => r ∣ 59, contradicting r ∈ {11, 683, 43691, 2796203}!
      have hdvd := chase_simple 715827883 59 p_715827883 (by decide)
        ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide)).trans h2d_dvd)
        (by decide) (by decide) (by decide) (by decide)
      rcases hpr_four with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd hdvd (by decide)
    · -- d = 37: 25781083 ∣ 2^37 + 1 => r ∣ 920753, contradicting r ∈ {11, 683, 43691, 2796203}!
      have hdvd := chase_simple 25781083 920753 p_25781083 (by decide)
        ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide)).trans h2d_dvd)
        (by decide) (by decide) (by decide) (by decide)
      rcases hpr_four with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd hdvd (by decide)
    · -- d = 43: 2932031007403 ∣ 2^43 + 1 => r ∣ 83, contradicting r ∈ {11, 683, 43691, 2796203}!
      have hdvd := chase_simple 2932031007403 83 p_2932031007403 (by decide)
        ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2d_dvd)
        (by decide) (by decide) (by decide) (by decide)
      rcases hpr_four with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd hdvd (by decide)
  rw [hu1, mul_one] at hu_eq
  rw [hu_eq]
  exact hpr_four

end ProofR3H1R1H2R1H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H2_R1.H1 :=
  ProofR3H1R1H2R1H1.main_proof
