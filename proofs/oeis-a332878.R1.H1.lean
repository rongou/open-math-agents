import OMAReductions.R_oeis_a332878_R1
import Mathlib

/- Step H1 of the reduction oeis-a332878.R1: A332878 is a permutation of the positive integers.

Write `b k` for the newest term at stage `k` and `g k = 1 + Omega (b k)`; the next term is the
least unused multiple of `g k`.

1. The terms are distinct, so they tend to infinity (`b_large`).
2. If the value `v` is taken by `g` at arbitrarily late stages, every multiple of `v` is a term
   (`lrs`). If `g k = v`, then `v` itself is a term (`driver_term`), and every multiple of `g k`
   below the next term is a term (`below_term`).
3. Arbitrarily large primes are terms (`big_prime_term`). If `g` is bounded, some value `v` is
   taken infinitely often, all multiples of `v` are terms, and after `v * 2 ^ e` the driver is
   `1 + Omega v + e`, which is a prime for a suitable `e`. If `g` is unbounded, take the first
   stage where `g` exceeds a large power of two `V`: the new term `x` has at least `V` prime
   factors, so `x >= 2 ^ V`, while the driver `G <= V` before it is small. All numbers
   `2 ^ e * G` below `x` are terms, and after them the driver is `1 + Omega G + e`; these values
   fill a long interval, which contains a large prime by Bertrand's postulate.
4. After a prime the driver is `2`, so every even number is a term. After `2 ^ (v - 2) * T`
   (`T` a prime) the driver is `v`, so every `v >= 2` is a driver at arbitrarily late stages and
   every `m >= 2` is a term. -/

namespace OMA.P_oeis_a332878_R1_H1
open OMA.S_oeis_a332878

/-- The newest term at stage `k`. -/
noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

/-- The driver: the next term is the least unused multiple of it. -/
noncomputable def g (k : ℕ) : ℕ := 1 + Omega (b k)

/-- The candidates for the next term. -/
def S (k : ℕ) : Set ℕ := {m | 0 < m ∧ m ∉ terms k ∧ g k ∣ m}

theorem le_sum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum := by
  intro l
  induction l with
  | nil => intro x h; simp at h
  | cons y l ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih x h
      simp only [List.sum_cons]
      omega

theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

theorem b_zero : b 0 = 1 := rfl

theorem b_succ (k : ℕ) : b (k + 1) = next (terms k) := rfl

theorem b_succ_eq (k : ℕ) : b (k + 1) = sInf (S k) := rfl

theorem g_pos (k : ℕ) : 1 ≤ g k := by
  unfold g
  omega

theorem mem_terms (k x : ℕ) : x ∈ terms k ↔ ∃ j, j ≤ k ∧ b j = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      have h' : x = 1 := by simpa [terms] using h
      exact ⟨0, le_refl 0, by rw [b_zero, h']⟩
    · rintro ⟨j, hj, h⟩
      have hj0 : j = 0 := by omega
      subst hj0
      rw [b_zero] at h
      simp [terms, ← h]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨k + 1, le_refl _, by rw [b_succ, h]⟩
      · exact ⟨j, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · exact Or.inr ⟨j, by omega, h⟩
      · have hj1 : j = k + 1 := by omega
        subst hj1
        exact Or.inl (by rw [← h, b_succ])

theorem S_nonempty (k : ℕ) : (S k).Nonempty := by
  have hg := g_pos k
  refine ⟨g k * ((terms k).sum + 1), Nat.mul_pos (by omega) (by omega), ?_, Dvd.intro _ rfl⟩
  intro hmem
  have h1 := le_sum _ _ hmem
  have h2 : 1 * ((terms k).sum + 1) ≤ g k * ((terms k).sum + 1) :=
    Nat.mul_le_mul_right _ hg
  omega

theorem b_succ_mem (k : ℕ) : b (k + 1) ∈ S k := by
  rw [b_succ_eq]
  exact Nat.sInf_mem (S_nonempty k)

theorem b_succ_le (k m : ℕ) (hm : m ∈ S k) : b (k + 1) ≤ m := by
  rw [b_succ_eq]
  exact Nat.sInf_le hm

theorem b_pos : ∀ k, 0 < b k := by
  intro k
  cases k with
  | zero => rw [b_zero]; omega
  | succ k => exact (b_succ_mem k).1

theorem b_ne (j k : ℕ) (h : j < k) : b j ≠ b k := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  intro heq
  exact (b_succ_mem i).2.1 ((mem_terms i _).mpr ⟨j, by omega, heq⟩)

theorem b_inj : Function.Injective b := by
  intro j k h
  rcases Nat.lt_trichotomy j k with hlt | heq | hgt
  · exact absurd h (b_ne j k hlt)
  · exact heq
  · exact absurd h.symm (b_ne k j hgt)

theorem b_large (B : ℕ) : ∃ N, ∀ k, N ≤ k → B < b k := by
  have hfin : (b ⁻¹' Set.Iic B).Finite := (Set.finite_Iic B).preimage b_inj.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk => ?_⟩
  by_contra hle
  have hmem : k ∈ b ⁻¹' Set.Iic B := by
    simp only [Set.mem_preimage, Set.mem_Iic]
    omega
  have := hN hmem
  omega

theorem early_bound (N : ℕ) : ∃ K, ∀ j, j < N → b j ≤ K :=
  ⟨(Finset.range N).sup b, fun j hj => Finset.le_sup (f := b) (Finset.mem_range.mpr hj)⟩

/-- A multiple of the driver below the next term is a term. -/
theorem below_term (k w : ℕ) (hd : g k ∣ w) (hw : 0 < w) (hlt : w < b (k + 1)) :
    ∃ j, b j = w := by
  by_contra hno
  push_neg at hno
  have hmem : w ∈ S k := by
    refine ⟨hw, ?_, hd⟩
    intro h
    obtain ⟨j, _, hj⟩ := (mem_terms k w).mp h
    exact hno j hj
  have := b_succ_le k w hmem
  omega

/-- The driver itself is a term. -/
theorem driver_term (k v : ℕ) (hv : g k = v) : ∃ j, b j = v := by
  by_cases hmem : v ∈ terms k
  · obtain ⟨j, _, hj⟩ := (mem_terms k v).mp hmem
    exact ⟨j, hj⟩
  · have hvpos : 0 < v := by
      have := g_pos k
      omega
    have hS : v ∈ S k := ⟨hvpos, hmem, by rw [hv]⟩
    have h1 := b_succ_le k v hS
    have h2 := b_succ_mem k
    have h3 : v ∣ b (k + 1) := by
      rw [← hv]
      exact h2.2.2
    have h4 := Nat.le_of_dvd h2.1 h3
    exact ⟨k + 1, by omega⟩

theorem lrs (v : ℕ) (hfreq : ∀ N, ∃ k, N ≤ k ∧ g k = v) (m : ℕ) (hm : 0 < m) (hvm : v ∣ m) :
    ∃ j, b j = m := by
  by_contra hno
  push_neg at hno
  obtain ⟨N, hN⟩ := b_large m
  obtain ⟨k, hk, hgk⟩ := hfreq N
  have hmem : m ∈ S k := by
    refine ⟨hm, ?_, by rw [hgk]; exact hvm⟩
    intro h
    obtain ⟨j, _, hj⟩ := (mem_terms k m).mp h
    exact hno j hj
  have h1 := b_succ_le k m hmem
  have h2 := hN (k + 1) (by omega)
  omega

theorem om_one : Omega 1 = 0 := by
  simp [Omega]

theorem om_prime (q : ℕ) (hq : q.Prime) : Omega q = 1 := by
  unfold Omega
  rw [Nat.primeFactorsList_prime hq]
  rfl

theorem om_mul (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) : Omega (x * y) = Omega x + Omega y := by
  unfold Omega
  rw [(Nat.perm_primeFactorsList_mul hx hy).length_eq, List.length_append]

theorem om_two_pow (e : ℕ) : Omega (2 ^ e) = e := by
  unfold Omega
  rw [Nat.Prime.primeFactorsList_pow Nat.prime_two, List.length_replicate]

theorem two_pow_len_le : ∀ l : List ℕ, (∀ q ∈ l, 2 ≤ q) → 2 ^ l.length ≤ l.prod := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons q l ih =>
    intro h
    have hq : 2 ≤ q := h q (by simp)
    have hl := ih (fun r hr => h r (by simp [hr]))
    rw [List.length_cons, List.prod_cons, pow_succ, Nat.mul_comm q]
    exact Nat.mul_le_mul hl hq

theorem two_pow_om_le (x : ℕ) (hx : 0 < x) : 2 ^ Omega x ≤ x := by
  have h := Nat.prod_primeFactorsList (by omega : x ≠ 0)
  have h2 := two_pow_len_le x.primeFactorsList
    (fun q hq => (Nat.prime_of_mem_primeFactorsList hq).two_le)
  unfold Omega
  omega

/-- A value taken infinitely often, when the driver is bounded. -/
theorem pigeon (V : ℕ) (hV : ∀ k, g k ≤ V) : ∃ v, ∀ N, ∃ k, N ≤ k ∧ g k = v := by
  by_contra hcon
  push_neg at hcon
  choose N hN using hcon
  have h1 : N (g ((Finset.range (V + 1)).sup N)) ≤ (Finset.range (V + 1)).sup N :=
    Finset.le_sup (f := N) (Finset.mem_range.mpr (by have := hV ((Finset.range (V + 1)).sup N); omega))
  exact hN _ _ h1 rfl

theorem big_prime_term (B : ℕ) : ∃ P, P.Prime ∧ B < P ∧ ∃ j, b j = P := by
  by_cases hbd : ∃ V, ∀ k, g k ≤ V
  · obtain ⟨V, hV⟩ := hbd
    obtain ⟨v, hfreq⟩ := pigeon V hV
    have hv1 : 1 ≤ v := by
      obtain ⟨k, _, hk⟩ := hfreq 0
      have := g_pos k
      omega
    obtain ⟨P, hPge, hP⟩ := Nat.exists_infinite_primes (B + Omega v + 2)
    obtain ⟨e, he⟩ : ∃ e, 1 + Omega v + e = P := ⟨P - 1 - Omega v, by omega⟩
    have hpow : 0 < 2 ^ e := by positivity
    obtain ⟨j, hj⟩ := lrs v hfreq (v * 2 ^ e) (Nat.mul_pos (by omega) hpow) (Dvd.intro _ rfl)
    have hgj : g j = P := by
      unfold g
      rw [hj, om_mul v (2 ^ e) (by omega) (by omega), om_two_pow]
      omega
    exact ⟨P, hP, by omega, driver_term j P hgj⟩
  · push_neg at hbd
    -- the first stage where the driver exceeds `V = 2 ^ (B + 5)`
    have hpowB : B < 2 ^ B := Nat.lt_two_pow_self
    have hVbig : 32 * (B + 1) ≤ 2 ^ (B + 5) := by
      have h1 : 2 ^ (B + 5) = 2 ^ B * 32 := by rw [pow_add]; norm_num
      omega
    have hex := hbd (2 ^ (B + 5))
    have hspec := Nat.find_spec hex
    have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
    have hk1 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hspec
      have hg0 : g 0 = 1 := by
        unfold g
        rw [b_zero, om_one]
      omega
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
    rw [hk] at hspec
    have hG : g k ≤ 2 ^ (B + 5) := by
      have := hmin k (by omega)
      omega
    have hG1 := g_pos k
    -- `G < 2 ^ L` and `1 + Omega G <= L <= B + 6`
    obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 (g k) + 1 := ⟨_, rfl⟩
    have hGL : g k < 2 ^ L := by
      rw [hL]
      exact Nat.lt_pow_succ_log_self (by norm_num) (g k)
    have hlog : Nat.log 2 (g k) ≤ B + 5 := by
      have h1 := Nat.log_mono_right (b := 2) hG
      rw [Nat.log_pow (by norm_num)] at h1
      exact h1
    have hom : Omega (g k) ≤ Nat.log 2 (g k) :=
      Nat.le_log_of_pow_le (by norm_num) (two_pow_om_le (g k) (by omega))
    -- the new term is at least `2 ^ (g (k + 1) - 1)`
    have hx : 2 ^ Omega (b (k + 1)) ≤ b (k + 1) := two_pow_om_le _ (b_pos (k + 1))
    have hg' : g (k + 1) = 1 + Omega (b (k + 1)) := rfl
    -- a prime in the interval
    obtain ⟨P, hP, hnP, hP2⟩ := Nat.exists_prime_lt_and_le_two_mul (B + L) (by omega)
    obtain ⟨e, he⟩ : ∃ e, 1 + Omega (g k) + e = P := ⟨P - 1 - Omega (g k), by omega⟩
    have heL : e + L ≤ Omega (b (k + 1)) := by omega
    have hw : 2 ^ e * g k < b (k + 1) := by
      have h1 : 2 ^ e * g k < 2 ^ e * 2 ^ L := Nat.mul_lt_mul_of_pos_left hGL (by positivity)
      have h2 : 2 ^ e * 2 ^ L = 2 ^ (e + L) := (pow_add 2 e L).symm
      have h3 : 2 ^ (e + L) ≤ 2 ^ Omega (b (k + 1)) := Nat.pow_le_pow_right (by norm_num) heL
      omega
    have hpow : 0 < 2 ^ e := by positivity
    obtain ⟨j, hj⟩ := below_term k (2 ^ e * g k) (Dvd.intro_left _ rfl)
      (Nat.mul_pos hpow (by omega)) hw
    have hgj : g j = P := by
      show 1 + Omega (b j) = P
      rw [hj, om_mul (2 ^ e) (g k) (by omega) (by omega), om_two_pow]
      omega
    exact ⟨P, hP, by omega, driver_term j P hgj⟩

theorem two_freq : ∀ N, ∃ k, N ≤ k ∧ g k = 2 := by
  intro N
  obtain ⟨K, hK⟩ := early_bound N
  obtain ⟨P, hP, hBP, j, hj⟩ := big_prime_term K
  refine ⟨j, ?_, ?_⟩
  · by_contra hlt
    have := hK j (by omega)
    omega
  · unfold g
    rw [hj, om_prime P hP]

theorem all_freq (v : ℕ) (hv : 2 ≤ v) : ∀ N, ∃ k, N ≤ k ∧ g k = v := by
  intro N
  rcases Nat.lt_or_ge v 3 with h | h
  · have hv2 : v = 2 := by omega
    rw [hv2]
    exact two_freq N
  · obtain ⟨K, hK⟩ := early_bound N
    obtain ⟨T, hTge, hT⟩ := Nat.exists_infinite_primes (K + 1)
    have hpow : 0 < 2 ^ (v - 2) := by positivity
    have h1 : 1 * T ≤ 2 ^ (v - 2) * T := Nat.mul_le_mul_right T hpow
    obtain ⟨j, hj⟩ := lrs 2 two_freq (2 ^ (v - 2) * T) (Nat.mul_pos hpow hT.pos)
      (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) T)
    refine ⟨j, ?_, ?_⟩
    · by_contra hlt
      have := hK j (by omega)
      omega
    · unfold g
      rw [hj, om_mul (2 ^ (v - 2)) T (by omega) hT.ne_zero, om_two_pow, om_prime T hT]
      omega

theorem all_terms (m : ℕ) (hm : 2 ≤ m) : ∃ j, b j = m :=
  lrs m (all_freq m hm) m (by omega) (dvd_refl m)

theorem length_terms (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

theorem rev_getD (k : ℕ) : ∀ n, k ≤ n → ∀ i, i < k + 1 →
    (terms n).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro i _; rfl
  | succ n hn ih =>
    intro i hi
    rw [terms_succ, List.reverse_cons,
      List.getD_append _ _ _ _ (by rw [List.length_reverse, length_terms]; omega)]
    exact ih i hi

theorem rev_last (l : List ℕ) (x : ℕ) : (x :: l).reverse.getD l.length 0 = x := by
  rw [List.reverse_cons, List.getD_append_right _ _ _ _ (by rw [List.length_reverse])]
  simp

theorem a_succ (k : ℕ) : a (k + 1) = b k := by
  have h := rev_getD k (k + 1) (by omega) k (by omega)
  have ha : a (k + 1) = (terms (k + 1)).reverse.getD k 0 := rfl
  rw [ha, h]
  cases k with
  | zero => rfl
  | succ j =>
    have h2 := rev_last (terms j) (next (terms j))
    rw [length_terms] at h2
    rw [terms_succ, h2, b_succ]

theorem perm : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn' : 1 ≤ n := hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show 1 ≤ a (k + 1)
    rw [a_succ]
    exact b_pos k
  · intro n hn n' hn' heq
    have h1 : 1 ≤ n := hn
    have h2 : 1 ≤ n' := hn'
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', n' = k' + 1 := ⟨n' - 1, by omega⟩
    rw [a_succ, a_succ] at heq
    have := b_inj heq
    omega
  · intro m hm
    have hm' : 1 ≤ m := hm
    rcases Nat.lt_or_ge m 2 with h | h
    · have hm1 : m = 1 := by omega
      exact ⟨1, by show 1 ≤ 1; omega, by rw [hm1, a_succ 0, b_zero]⟩
    · obtain ⟨j, hj⟩ := all_terms m h
      exact ⟨j + 1, by show 1 ≤ j + 1; omega, by rw [a_succ, hj]⟩

end OMA.P_oeis_a332878_R1_H1

theorem OMA.solution : OMA.R_oeis_a332878_R1.H1 := OMA.P_oeis_a332878_R1_H1.perm
