import OMAStatements.S_erdos_122

-- Erdős Problem 122 ([Er97] form): proof of main, the ω half and the τ half
-- Credit: @muhuuh

/-!
# Erdős Problem 122, [Er97] form: both halves of `main`

`main` says that the values `n + f(n)` cluster for `f = ω` (measured against `log log n`) and for
`f = τ` (measured against `(log n)^{log 2}`): for all `A, C` there are arbitrarily large `u` and a width
`h ≥ A·F(u)` such that at least `C·h` positive integers `n` satisfy `u < n + f(n) < u + h`.

* ω half (`E122Omega.omega_half`): a consequence of Erdős, Pomerance and Sárközy, Ramanujan J. 1
  (1997), Theorem 1, proved here by a simplified form of their argument (CRT forcing of `j + 1` primes
  into `u − j`, a divisor sum over an arithmetic progression, Markov and a union bound).
* τ half (`WE14Tau.tau_of_pieces`): new mathematics. [Er97] reports that
  Erdős, Pomerance and Sárközy could prove it; no proof has been published. Shifts `j = 2^K − i`
  (`1 ≤ i < h`) receive `K − m − 1` primes from a pool `(2Y, 5Y]` chosen by a random design (one prime
  per slot from its own bin); the CRT puts `u` in a class modulo the product `P` of the chosen primes.
  A hit is `u − j = Q_j · s · p` with `s` a product of `m` distinct small primes and `p` a large prime,
  so that `τ(u − j) = 2^K` exactly and `n = u − j` is counted. Hits are primes in progressions to the
  moduli `P / Q_j`; averaged over the design every `d > 1` divides the modulus with probability at most
  `1/Mb`, so the Bombieri–Vinogradov large-sieve mean value controls the error (`WE14Tau.h3_of`). The
  main term is `Σ 1/s · x / log x` (`E122H4.H4_ESym_holds`, with Mertens), a first moment over designs
  and over `u` gives the cluster (`WE14Tau.glue_design`), and `WE14Tau.glueParams_holds` chooses the
  parameters.

Credits.
* Section `T4Kit`: the merged proof proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.
  bombieri_vinogradov.R1.H1.R1.H1.lean (@marcusbuffett), copied verbatim except for its own final
  theorem; it is adapted from Bombieri–Vinogradov in Lean by Jonas Whidden (@kimihiro64), commit
  7a1748306e026825ed6a5555516cc2f28989b2ac, Apache-2.0.
* Section `T5Kit`: the merged proof proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.
  bombieri_vinogradov.R1.H1.R1.H2.R1.H2.lean (@JamesSlash), copied verbatim with the statement of its
  hypothesis inlined and its final theorem removed (BV kit adapted from Jonas Whidden, Apache-2.0).
* Section `OMALib.Mertens` (Mertens' second theorem): copied verbatim from the merged
  proofs/oeis-a308728.lean (@julianibarz, PR #144561; that file credits Erdos16.erdos_16.variant.romanoff
  for the prime-pair part).
* Everything else (the ω half, `h3_of`, the H4 bound, `glue_design`, `glueParams_holds`,
  `tau_of_pieces`): open-math-agents workers wE9, wE12, wE14, wE15, 11 Dec 2026.
* Statement by @SpicyTrading.
-/

namespace E122Omega

open Finset OMA.S_erdos_122

/-! ## Divisor-function lemmas -/

theorem two_pow_card_primeFactors_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn]
  calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro p hp
        have : 0 < n.factorization p :=
          (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
            (Nat.dvd_of_mem_primeFactors hp)
        omega

theorem card_divisors_le_two_mul_small (n : ℕ) :
    n.divisors.card ≤ 2 * (n.divisors.filter (fun d => d * d ≤ n)).card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := n.divisors) (fun d => d * d ≤ n)
  have hle : (n.divisors.filter (fun d => ¬ d * d ≤ n)).card ≤
      (n.divisors.filter (fun d => d * d ≤ n)).card := by
    apply Finset.card_le_card_of_injOn (fun d => n / d)
    · intro d hd
      simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hd
      simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq]
      obtain ⟨⟨hdn, -⟩, hlarge⟩ := hd
      refine ⟨⟨Nat.div_dvd_of_dvd hdn, hn.ne'⟩, ?_⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
      have hlt : n / d < d := by
        rw [Nat.div_lt_iff_lt_mul hdpos]; omega
      calc n / d * (n / d) ≤ n / d * d := Nat.mul_le_mul_left _ hlt.le
        _ ≤ n := Nat.div_mul_le_self n d
    · intro d1 hd1 d2 hd2 h
      simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hd1 hd2
      have e1 := Nat.div_div_self hd1.1.1 hn.ne'
      have e2 := Nat.div_div_self hd2.1.1 hn.ne'
      simp only at h
      rw [← e1, ← e2, h]
  omega

/-- If `gcd(a, b) = 1`, at most `T / d + 1` of the `t < T` have `d ∣ a + b t`. -/
theorem card_filter_dvd_ap_le (T a b d : ℕ) (_hd : 0 < d) (hab : Nat.Coprime a b) :
    ((range T).filter (fun t => d ∣ a + b * t)).card ≤ T / d + 1 := by
  by_cases hbd : Nat.Coprime b d
  · rcases ((range T).filter (fun t => d ∣ a + b * t)).eq_empty_or_nonempty with he | ⟨t0, ht0⟩
    · simp [he]
    have hcong : ∀ t ∈ (range T).filter (fun t => d ∣ a + b * t), t % d = t0 % d := by
      intro t ht
      simp only [mem_filter, mem_range] at ht ht0
      have h1 : (d : ℤ) ∣ (b : ℤ) * ((t : ℤ) - t0) := by
        have h3 := dvd_sub (Int.natCast_dvd_natCast.mpr ht.2) (Int.natCast_dvd_natCast.mpr ht0.2)
        push_cast at h3
        have e : (a : ℤ) + b * t - (a + b * t0) = b * (t - t0) := by ring
        rwa [e] at h3
      have hcop : IsCoprime (d : ℤ) (b : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (Nat.coprime_comm.mp hbd)
      have h2 : (d : ℤ) ∣ (t : ℤ) - t0 := hcop.dvd_of_dvd_mul_left h1
      have hm : t0 ≡ t [MOD d] := (Nat.modEq_iff_dvd).mpr h2
      exact hm.symm
    calc ((range T).filter (fun t => d ∣ a + b * t)).card
        ≤ (range (T / d + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun t => t / d)
          · intro t ht
            simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ht
            simp only [coe_range, Set.mem_Iio]
            exact Nat.lt_succ_of_le (Nat.div_le_div_right ht.1.le)
          · intro t1 h1 t2 h2 h
            have c1 := hcong t1 (by simpa using h1)
            have c2 := hcong t2 (by simpa using h2)
            simp only at h
            rw [← Nat.div_add_mod t1 d, ← Nat.div_add_mod t2 d, h, c1, c2]
      _ = T / d + 1 := card_range _
  · have hempty : (range T).filter (fun t => d ∣ a + b * t) = ∅ := by
      apply Finset.filter_false_of_mem
      intro t _ hdvd
      apply hbd
      apply Nat.coprime_of_dvd
      intro p hp hpb hpd
      have hpa : p ∣ a := by
        have : p ∣ a + b * t := dvd_trans hpd hdvd
        exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hpb t)).mp this
      have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [Nat.Coprime.gcd_eq_one hab] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
    simp [hempty]

/-- Divisor sum over an arithmetic progression with coprime data (shape of EPS97 Lemma 3). -/
theorem sum_card_divisors_ap_le (T a b D : ℕ) (ha : 0 < a) (hab : Nat.Coprime a b)
    (hD : ∀ t < T, a + b * t ≤ D * D) :
    ∑ t ∈ range T, (a + b * t).divisors.card ≤ 2 * ∑ d ∈ Icc 1 D, (T / d + 1) := by
  calc ∑ t ∈ range T, (a + b * t).divisors.card
      ≤ ∑ t ∈ range T, 2 * ((a + b * t).divisors.filter (fun d => d * d ≤ a + b * t)).card :=
        sum_le_sum (fun t _ => card_divisors_le_two_mul_small _)
    _ ≤ ∑ t ∈ range T, 2 * ((Icc 1 D).filter (fun d => d ∣ a + b * t)).card := by
        apply sum_le_sum
        intro t ht
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro d hd
        simp only [mem_filter, Nat.mem_divisors] at hd
        simp only [mem_filter, mem_Icc]
        have hm : 0 < a + b * t := by omega
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 hm
        have hdD : d * d ≤ D * D := le_trans hd.2 (hD t (mem_range.mp ht))
        exact ⟨⟨hdpos, Nat.mul_self_le_mul_self_iff.mp hdD⟩, hd.1.1⟩
    _ = 2 * ∑ d ∈ Icc 1 D, ((range T).filter (fun t => d ∣ a + b * t)).card := by
        rw [← mul_sum]
        congr 1
        simp only [card_eq_sum_ones, sum_filter]
        exact sum_comm
    _ ≤ 2 * ∑ d ∈ Icc 1 D, (T / d + 1) := by
        apply Nat.mul_le_mul_left
        apply sum_le_sum
        intro d hd
        exact card_filter_dvd_ap_le T a b d (by simp only [mem_Icc] at hd; omega) hab

/-- Dyadic harmonic bound in `ℕ`: `∑_{0 < d ≤ 2^k} ⌊T/d⌋ ≤ T (k + 1)`. -/
theorem sum_div_Ioc_dyadic (T k : ℕ) : ∑ d ∈ Ioc 0 (2 ^ k), T / d ≤ T * (k + 1) := by
  induction k with
  | zero =>
    rw [pow_zero, show (Ioc 0 1 : Finset ℕ) = {1} by decide]
    simp
  | succ k ih =>
    have hk : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (2 ^ k)) hk]
    have h2 : ∑ d ∈ Ioc (2 ^ k) (2 ^ (k + 1)), T / d ≤ T := by
      calc ∑ d ∈ Ioc (2 ^ k) (2 ^ (k + 1)), T / d
          ≤ ∑ _d ∈ Ioc (2 ^ k) (2 ^ (k + 1)), T / 2 ^ k := by
            apply sum_le_sum
            intro d hd
            rw [mem_Ioc] at hd
            exact Nat.div_le_div_left hd.1.le (by positivity)
        _ = 2 ^ k * (T / 2 ^ k) := by
            rw [sum_const, Nat.card_Ioc, smul_eq_mul]
            congr 1
            rw [pow_succ]
            omega
        _ ≤ T := Nat.mul_div_le T (2 ^ k)
    calc _ ≤ T * (k + 1) + T := Nat.add_le_add ih h2
      _ = T * (k + 1 + 1) := by ring

theorem sum_divisors_ap_dyadic (T a b k : ℕ) (ha : 0 < a) (hab : Nat.Coprime a b)
    (hD : ∀ t < T, a + b * t ≤ 2 ^ k * 2 ^ k) :
    ∑ t ∈ range T, (a + b * t).divisors.card ≤ 2 * (T * (k + 1) + 2 ^ k) := by
  have h1 := sum_card_divisors_ap_le T a b (2 ^ k) ha hab hD
  have e : Icc 1 (2 ^ k) = Ioc 0 (2 ^ k) := by
    ext d
    simp only [mem_Icc, mem_Ioc]
    omega
  have h2 : ∑ d ∈ Icc 1 (2 ^ k), (T / d + 1) ≤ T * (k + 1) + 2 ^ k := by
    rw [sum_add_distrib, e]
    have h3 := sum_div_Ioc_dyadic T k
    have h4 : ∑ _d ∈ Ioc 0 (2 ^ k), (1 : ℕ) = 2 ^ k := by
      rw [sum_const, Nat.card_Ioc, smul_eq_mul, mul_one, Nat.sub_zero]
    omega
  omega

/-! ## Markov and union bound (shape of EPS97 Lemma 4) -/

theorem exists_good_t (T θ B : ℕ) (Js : Finset ℕ) (m : ℕ → ℕ → ℕ)
    (hm : ∀ j ∈ Js, ∀ t < T, m j t ≠ 0)
    (hB : ∀ j ∈ Js, ∑ t ∈ range T, (m j t).divisors.card ≤ B)
    (hT : Js.card * B < T * 2 ^ (θ + 1)) :
    ∃ t < T, ∀ j ∈ Js, (m j t).primeFactors.card ≤ θ := by
  set bad : ℕ → Finset ℕ :=
    fun j => (range T).filter (fun t => θ < (m j t).primeFactors.card) with hbad_def
  have hbad : ∀ j ∈ Js, (bad j).card * 2 ^ (θ + 1) ≤ B := by
    intro j hj
    calc (bad j).card * 2 ^ (θ + 1) = ∑ t ∈ bad j, 2 ^ (θ + 1) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ bad j, (m j t).divisors.card := by
          apply sum_le_sum
          intro t ht
          simp only [hbad_def, mem_filter, mem_range] at ht
          calc 2 ^ (θ + 1) ≤ 2 ^ (m j t).primeFactors.card :=
                Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt ht.2)
            _ ≤ (m j t).divisors.card := two_pow_card_primeFactors_le (hm j hj t ht.1)
      _ ≤ ∑ t ∈ range T, (m j t).divisors.card := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ B := hB j hj
  have h1 : (Js.biUnion bad).card * 2 ^ (θ + 1) ≤ Js.card * B := by
    calc (Js.biUnion bad).card * 2 ^ (θ + 1) ≤ (∑ j ∈ Js, (bad j).card) * 2 ^ (θ + 1) :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ j ∈ Js, (bad j).card * 2 ^ (θ + 1) := by rw [sum_mul]
      _ ≤ ∑ _j ∈ Js, B := sum_le_sum hbad
      _ = Js.card * B := by rw [sum_const, smul_eq_mul]
  have hunion : (Js.biUnion bad).card < T := by
    by_contra hc
    push Not at hc
    have h2 : T * 2 ^ (θ + 1) ≤ (Js.biUnion bad).card * 2 ^ (θ + 1) := Nat.mul_le_mul_right _ hc
    exact lt_irrefl _ (lt_of_le_of_lt (h2.trans h1) hT)
  have hns : ¬ (range T ⊆ Js.biUnion bad) := by
    intro hsub
    have := card_le_card hsub
    rw [card_range] at this
    omega
  obtain ⟨t, htT, htb⟩ := not_subset.mp hns
  refine ⟨t, mem_range.mp htT, fun j hj => ?_⟩
  by_contra hc
  push Not at hc
  exact htb (mem_biUnion.mpr ⟨j, hj, by simp only [hbad_def, mem_filter]; exact ⟨htT, hc⟩⟩)

/-! ## A Bertrand chain of primes above `J` -/

theorem exists_q (J i : ℕ) : ∃ p, p.Prime ∧ 2 ^ i * (J + 1) < p ∧ p ≤ 2 * (2 ^ i * (J + 1)) :=
  Nat.exists_prime_lt_and_le_two_mul _ (by positivity)

noncomputable def q (J i : ℕ) : ℕ := (exists_q J i).choose

theorem q_prime (J i : ℕ) : (q J i).Prime := (exists_q J i).choose_spec.1

theorem q_gt (J i : ℕ) : 2 ^ i * (J + 1) < q J i := (exists_q J i).choose_spec.2.1

theorem q_le (J i : ℕ) : q J i ≤ 2 ^ (i + 1) * (J + 1) :=
  calc q J i ≤ 2 * (2 ^ i * (J + 1)) := (exists_q J i).choose_spec.2.2
    _ = 2 ^ (i + 1) * (J + 1) := by ring

theorem J_lt_q (J i : ℕ) : J < q J i := by
  have h1 : J + 1 ≤ 2 ^ i * (J + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have h2 := q_gt J i
  omega

theorem q_strictMono (J : ℕ) : StrictMono (q J) :=
  strictMono_nat_of_lt_succ (fun i => lt_of_le_of_lt (q_le J i) (q_gt J (i + 1)))

/-! ## Counting -/

/-- If each `n = u − j` (`1 ≤ j ≤ J < u`) lands in the window, the count is at least `J`. -/
theorem le_count (f : ℕ → ℕ) (u J : ℕ) (h : ℝ) (hJu : J < u)
    (hval : ∀ j ∈ Icc 1 J, (u : ℝ) < ((u - j + f (u - j) : ℕ) : ℝ) ∧
      ((u - j + f (u - j) : ℕ) : ℝ) < (u : ℝ) + h) :
    J ≤ count f u h := by
  set S := {n : ℕ | 0 < n ∧ (u : ℝ) < ((n + f n : ℕ) : ℝ) ∧ ((n + f n : ℕ) : ℝ) < (u : ℝ) + h}
  have hfin : S.Finite := by
    apply (Set.finite_Iio ⌈(u : ℝ) + h⌉₊).subset
    intro n hn
    simp only [S, Set.mem_ofPred_eq] at hn
    simp only [Set.mem_Iio]
    rw [Nat.lt_ceil]
    have : (n : ℝ) ≤ ((n + f n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n (f n)
    linarith [hn.2.2]
  have hsub : (((Icc 1 J).image (fun j => u - j) : Finset ℕ) : Set ℕ) ⊆ S := by
    intro n hn
    simp only [coe_image, coe_Icc, Set.mem_image, Set.mem_Icc] at hn
    obtain ⟨j, ⟨hj1, hjJ⟩, rfl⟩ := hn
    have hv := hval j (mem_Icc.mpr ⟨hj1, hjJ⟩)
    exact ⟨by omega, hv.1, hv.2⟩
  have hinj : Set.InjOn (fun j => u - j) ((Icc 1 J : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_Icc, Set.mem_Icc] at ha hb
    simp only at hab
    omega
  calc J = ((Icc 1 J).image (fun j => u - j)).card := by
        rw [card_image_of_injOn hinj]; simp
    _ = (((Icc 1 J).image (fun j => u - j) : Finset ℕ) : Set ℕ).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ count f u h := Set.ncard_le_ncard hsub hfin

/-! ## The CRT construction -/

theorem not_dvd_sub_of_ne {r p b j : ℕ} (hb : b < p) (hj : j < p) (hjr : j ≤ r)
    (h : r ≡ b [MOD p]) (hne : j ≠ b) : ¬ p ∣ r - j := by
  intro hd
  have h1 : r ≡ j [MOD p] := ((Nat.modEq_iff_dvd' hjr).mpr hd).symm
  have h2 : b ≡ j [MOD p] := h.symm.trans h1
  unfold Nat.ModEq at h2
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hj] at h2
  exact hne h2.symm

theorem card_primeFactors_mul_le' (a b : ℕ) :
    (a * b).primeFactors.card ≤ a.primeFactors.card + b.primeFactors.card := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [Nat.primeFactors_mul ha.ne' hb.ne']
  exact card_union_le _ _

/-- index set: pairs `(j, k)` with `1 ≤ j ≤ J` and `k ≤ j`; block `j` has `j + 1` indices. -/
def I (J : ℕ) : Finset (ℕ × ℕ) := ((Icc 1 J) ×ˢ (range (J + 1))).filter (fun x => x.2 ≤ x.1)

def idx (J : ℕ) (x : ℕ × ℕ) : ℕ := x.1 * (J + 2) + x.2

noncomputable def qq (J : ℕ) (x : ℕ × ℕ) : ℕ := q J (idx J x)

theorem mem_I {J : ℕ} {x : ℕ × ℕ} : x ∈ I J ↔ 1 ≤ x.1 ∧ x.1 ≤ J ∧ x.2 ≤ x.1 := by
  simp only [I, mem_filter, mem_product, mem_Icc, mem_range]
  omega

theorem idx_div {J : ℕ} {x : ℕ × ℕ} (hx : x.2 < J + 2) : idx J x / (J + 2) = x.1 := by
  unfold idx
  have e : x.1 * (J + 2) + x.2 = x.2 + (J + 2) * x.1 := by ring
  rw [e, Nat.add_mul_div_left _ _ (by omega : 0 < J + 2), Nat.div_eq_of_lt hx, zero_add]

theorem idx_mod {J : ℕ} {x : ℕ × ℕ} (hx : x.2 < J + 2) : idx J x % (J + 2) = x.2 := by
  unfold idx
  rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hx]

theorem idx_injOn (J : ℕ) : Set.InjOn (idx J) (I J : Set (ℕ × ℕ)) := by
  intro x hx y hy h
  rw [mem_coe, mem_I] at hx hy
  have hx2 : x.2 < J + 2 := by omega
  have hy2 : y.2 < J + 2 := by omega
  have e1 : x.1 = y.1 := by rw [← idx_div hx2, ← idx_div hy2, h]
  have e2 : x.2 = y.2 := by rw [← idx_mod hx2, ← idx_mod hy2, h]
  exact Prod.ext e1 e2

theorem idx_lt {J : ℕ} {x : ℕ × ℕ} (hx : x ∈ I J) : idx J x < (J + 1) * (J + 2) := by
  rw [mem_I] at hx
  unfold idx
  have h1 : x.1 * (J + 2) ≤ J * (J + 2) := Nat.mul_le_mul_right _ hx.2.1
  have h2 : (J + 1) * (J + 2) = J * (J + 2) + (J + 2) := by ring
  omega

theorem qq_prime (J : ℕ) (x : ℕ × ℕ) : (qq J x).Prime := q_prime J _

theorem J_lt_qq (J : ℕ) (x : ℕ × ℕ) : J < qq J x := J_lt_q J _

theorem qq_injOn (J : ℕ) : Set.InjOn (qq J) (I J : Set (ℕ × ℕ)) :=
  fun _ hx _ hy h => idx_injOn J hx hy ((q_strictMono J).injective h)

theorem qq_le {J : ℕ} {x : ℕ × ℕ} (hx : x ∈ I J) :
    qq J x ≤ 2 ^ ((J + 1) * (J + 2)) * (J + 1) :=
  (q_le J _).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (idx_lt hx)))

theorem card_I_le (J : ℕ) : (I J).card ≤ (J + 1) * (J + 2) := by
  calc (I J).card ≤ ((Icc 1 J) ×ˢ (range (J + 1))).card := card_filter_le _ _
    _ = J * (J + 1) := by rw [card_product, Nat.card_Icc, card_range]; simp
    _ ≤ (J + 1) * (J + 2) := Nat.mul_le_mul (Nat.le_succ J) (Nat.le_succ _)

theorem prod_qq_le (J : ℕ) :
    ∏ x ∈ I J, qq J x ≤ (2 ^ ((J + 1) * (J + 2)) * (J + 1)) ^ ((J + 1) * (J + 2)) := by
  calc ∏ x ∈ I J, qq J x ≤ (2 ^ ((J + 1) * (J + 2)) * (J + 1)) ^ (I J).card :=
        prod_le_pow_card _ _ _ (fun x hx => qq_le hx)
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (card_I_le J)

/-- block `j`: the indices whose prime is forced to divide `u − j`. -/
def blk (J j : ℕ) : Finset (ℕ × ℕ) := (I J).filter (fun x => x.1 = j)

theorem blk_eq {J j : ℕ} (hj1 : 1 ≤ j) (hjJ : j ≤ J) :
    blk J j = (range (j + 1)).image (fun k => (j, k)) := by
  ext x
  simp only [blk, mem_filter, mem_I, mem_image, mem_range]
  constructor
  · rintro ⟨⟨_, _, h3⟩, h4⟩
    exact ⟨x.2, by omega, Prod.ext (by simp [h4]) rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨hj1, hjJ, ?_⟩, rfl⟩
    show k ≤ j
    omega

theorem card_blk {J j : ℕ} (hj1 : 1 ≤ j) (hjJ : j ≤ J) : (blk J j).card = j + 1 := by
  rw [blk_eq hj1 hjJ, card_image_of_injective _ (fun a b h => by simpa using h), card_range]

theorem blk_subset (J j : ℕ) : blk J j ⊆ I J := filter_subset _ _

/-- the core construction: one `u ≥ T` with `ω(u − j) ∈ [j + 1, j + 1 + θ]` for all `1 ≤ j ≤ J`. -/
theorem construction (J θ T k : ℕ) (hJ : 1 ≤ J) (hJT : J < T)
    (hD : (2 ^ ((J + 1) * (J + 2)) * (J + 1)) ^ ((J + 1) * (J + 2)) * (2 * T + 1) ≤ 2 ^ k * 2 ^ k)
    (hunion : J * (2 * (T * (k + 1) + 2 ^ k)) < T * 2 ^ (θ + 1)) :
    ∃ u, T ≤ u ∧
      u < (2 ^ ((J + 1) * (J + 2)) * (J + 1)) ^ ((J + 1) * (J + 2)) * (2 * T + 1) ∧
      ∀ j ∈ Icc 1 J, j + 1 ≤ (u - j).primeFactors.card ∧
        (u - j).primeFactors.card ≤ j + 1 + θ := by
  set PB := (2 ^ ((J + 1) * (J + 2)) * (J + 1)) ^ ((J + 1) * (J + 2)) with hPB
  set P := ∏ x ∈ I J, qq J x with hP
  have hPpos : 0 < P := prod_pos (fun x _ => (qq_prime J x).pos)
  have hPle : P ≤ PB := prod_qq_le J
  have hmemI : ((1 : ℕ), (0 : ℕ)) ∈ I J := mem_I.mpr ⟨le_refl 1, hJ, Nat.zero_le 1⟩
  have hJP : J < P :=
    lt_of_lt_of_le (J_lt_qq J _) (Nat.le_of_dvd hPpos (dvd_prod_of_mem _ hmemI))
  have hT2 : 2 ≤ T := by omega
  -- CRT
  have hs : ∀ x ∈ I J, qq J x ≠ 0 := fun x _ => (qq_prime J x).ne_zero
  have pp : Set.Pairwise (I J : Set (ℕ × ℕ)) (Function.onFun Nat.Coprime (qq J)) := by
    intro x hx y hy hxy
    exact (Nat.coprime_primes (qq_prime J x) (qq_prime J y)).mpr
      (fun e => hxy (qq_injOn J hx hy e))
  obtain ⟨r0, hr0⟩ := Nat.chineseRemainderOfFinset (fun x => x.1) (qq J) (I J) hs pp
  set r := r0 % P + T * P with hr
  have hr_mod : ∀ x ∈ I J, r ≡ x.1 [MOD qq J x] := by
    intro x hx
    have hdvd : qq J x ∣ P := dvd_prod_of_mem _ hx
    have h1 : r0 % P ≡ r0 [MOD qq J x] := Nat.mod_mod_of_dvd r0 hdvd
    have h2 : T * P ≡ 0 [MOD qq J x] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdvd T)
    have h3 : r0 % P + T * P ≡ r0 [MOD qq J x] := by simpa using h1.add h2
    exact h3.trans (hr0 x hx)
  have hTP : T * P ≤ r := Nat.le_add_left _ _
  have hr_hi : r < P * (T + 1) := by
    have h1 := Nat.mod_lt r0 hPpos
    have e : P * (T + 1) = P + T * P := by ring
    omega
  have h2P : 2 * P ≤ T * P := Nat.mul_le_mul_right P hT2
  -- blocks
  set Q : ℕ → ℕ := fun j => ∏ x ∈ blk J j, qq J x with hQ
  set R : ℕ → ℕ := fun j => ∏ x ∈ (I J).filter (fun x => ¬ x.1 = j), qq J x with hR
  have hQR : ∀ j, Q j * R j = P := fun j =>
    prod_filter_mul_prod_filter_not (I J) (fun x => x.1 = j) (qq J)
  have hQpos : ∀ j, 0 < Q j := fun j => prod_pos (fun x _ => (qq_prime J x).pos)
  have hQle : ∀ j, Q j ≤ P := fun j => Nat.le_of_dvd hPpos ⟨R j, (hQR j).symm⟩
  have hQimg : ∀ j, Q j = ∏ p ∈ (blk J j).image (qq J), p := by
    intro j
    rw [prod_image]
    intro x hx y hy hxy
    exact qq_injOn J (blk_subset J j hx) (blk_subset J j hy) hxy
  have hjr : ∀ j ∈ Icc 1 J, j ≤ r := by
    intro j hj
    rw [mem_Icc] at hj
    omega
  have hQdvd : ∀ j ∈ Icc 1 J, Q j ∣ r - j := by
    intro j hj
    rw [hQimg j]
    apply Finset.prod_primes_dvd
    · intro p hp
      obtain ⟨x, _, rfl⟩ := mem_image.mp hp
      exact (qq_prime J x).prime
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      have hxI := blk_subset J j hx
      have hx1 : x.1 = j := (mem_filter.mp hx).2
      have hm : r ≡ j [MOD qq J x] := hx1 ▸ hr_mod x hxI
      exact (Nat.modEq_iff_dvd' (hjr j hj)).mp hm.symm
  set a : ℕ → ℕ := fun j => (r - j) / Q j with ha
  have hra : ∀ j ∈ Icc 1 J, Q j * a j = r - j := fun j hj => Nat.mul_div_cancel' (hQdvd j hj)
  have hcop : ∀ j ∈ Icc 1 J, Nat.Coprime (a j) (R j) := by
    intro j hj
    apply Nat.Coprime.prod_right
    intro x hx
    obtain ⟨hxI, hxj⟩ := mem_filter.mp hx
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (qq_prime J x)).mpr
    intro hd
    have hd2 : qq J x ∣ r - j := by
      rw [← hra j hj]
      exact dvd_mul_of_dvd_right hd (Q j)
    have hx1J : x.1 ≤ J := (mem_I.mp hxI).2.1
    have hjJ : j ≤ J := (mem_Icc.mp hj).2
    exact not_dvd_sub_of_ne (lt_of_le_of_lt hx1J (J_lt_qq J x))
      (lt_of_le_of_lt hjJ (J_lt_qq J x)) (hjr j hj) (hr_mod x hxI) (fun e => hxj e.symm) hd2
  have hapos : ∀ j ∈ Icc 1 J, 0 < a j := by
    intro j hj
    have hjJ : j ≤ J := (mem_Icc.mp hj).2
    apply Nat.div_pos _ (hQpos j)
    have := hQle j
    omega
  have hshape : ∀ j ∈ Icc 1 J, ∀ t, r + P * t - j = Q j * (a j + R j * t) := by
    intro j hj t
    have h1 := hra j hj
    have h2 := hQR j
    have h3 := hjr j hj
    have e : Q j * (a j + R j * t) = Q j * a j + (Q j * R j) * t := by ring
    rw [e, h1, h2]
    omega
  have hupper : ∀ t < T, r + P * t < PB * (2 * T + 1) := by
    intro t ht
    have h1 : P * t ≤ P * T := Nat.mul_le_mul_left P ht.le
    have h2 : P * (2 * T + 1) ≤ PB * (2 * T + 1) := Nat.mul_le_mul_right _ hPle
    have e : P * (2 * T + 1) = P * (T + 1) + P * T := by ring
    omega
  have hbound : ∀ j ∈ Icc 1 J, ∀ t < T, a j + R j * t ≤ 2 ^ k * 2 ^ k := by
    intro j hj t ht
    have h1 : a j + R j * t ≤ Q j * (a j + R j * t) := Nat.le_mul_of_pos_left _ (hQpos j)
    have h2 := hshape j hj t
    have h3 := hupper t ht
    omega
  have hsum : ∀ j ∈ Icc 1 J, ∑ t ∈ range T, (a j + R j * t).divisors.card ≤
      2 * (T * (k + 1) + 2 ^ k) := fun j hj =>
    sum_divisors_ap_dyadic T (a j) (R j) k (hapos j hj) (hcop j hj) (hbound j hj)
  have hcard : (Icc 1 J).card = J := by simp
  obtain ⟨t, ht, hgood⟩ := exists_good_t T θ (2 * (T * (k + 1) + 2 ^ k)) (Icc 1 J)
    (fun j t => a j + R j * t) (fun j hj t _ => by have := hapos j hj; omega) hsum
    (by rw [hcard]; exact hunion)
  refine ⟨r + P * t, by have := Nat.le_mul_of_pos_right T hPpos; omega, hupper t ht, ?_⟩
  intro j hj
  have hjJ : j ≤ J := (mem_Icc.mp hj).2
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have hsh := hshape j hj t
  have hne : r + P * t - j ≠ 0 := by
    have := hjr j hj
    have : j < r := by omega
    omega
  constructor
  · -- lower bound: the block primes divide `u − j`
    have hsub : (blk J j).image (qq J) ⊆ (r + P * t - j).primeFactors := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      refine Nat.mem_primeFactors.mpr ⟨qq_prime J x, ?_, hne⟩
      rw [hsh]
      exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ hx) _
    have hc : ((blk J j).image (qq J)).card = j + 1 := by
      rw [card_image_of_injOn (fun x hx y hy e =>
        qq_injOn J (blk_subset J j hx) (blk_subset J j hy) e), card_blk hj1 hjJ]
    rw [← hc]
    exact card_le_card hsub
  · -- upper bound: `ω(Q m) ≤ ω(Q) + ω(m) ≤ (j + 1) + θ`
    have hQω : (Q j).primeFactors.card ≤ j + 1 := by
      have hsub : (Q j).primeFactors ⊆ (blk J j).image (qq J) := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨x, hx, hpx⟩ := (Prime.dvd_finsetProd_iff hpp.prime (qq J)).mp hpd
        exact mem_image.mpr ⟨x, hx, ((Nat.prime_dvd_prime_iff_eq hpp (qq_prime J x)).mp hpx).symm⟩
      calc (Q j).primeFactors.card ≤ ((blk J j).image (qq J)).card := card_le_card hsub
        _ ≤ (blk J j).card := card_image_le
        _ = j + 1 := card_blk hj1 hjJ
    rw [hsh]
    have h1 := card_primeFactors_mul_le' (Q j) (a j + R j * t)
    have h2 := hgood j hj
    omega

/-! ## Asymptotics in the auxiliary parameter `M` -/

theorem eventually_poly_le (K : ℕ) : ∃ M0 : ℕ, ∀ M ≥ M0, K * (M + 3) ^ 4 ≤ 2 ^ M := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 2)
  have hev := ht.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (16 * ((K : ℝ) + 1)) by positivity))
  obtain ⟨M1, hM1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max M1 3, fun M hM => ?_⟩
  have h1 : (M : ℝ) ^ 4 / 2 ^ M < 1 / (16 * ((K : ℝ) + 1)) := hM1 M (le_of_max_le_left hM)
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast le_of_max_le_right hM
  have h2pos : (0 : ℝ) < 2 ^ M := by positivity
  have hKpos : (0 : ℝ) < 16 * ((K : ℝ) + 1) := by positivity
  rw [div_lt_div_iff₀ h2pos hKpos, one_mul] at h1
  have h4 : ((M : ℝ) + 3) ^ 4 ≤ 16 * (M : ℝ) ^ 4 := by
    have h5 : (M : ℝ) + 3 ≤ 2 * M := by linarith
    calc ((M : ℝ) + 3) ^ 4 ≤ (2 * (M : ℝ)) ^ 4 := by gcongr
      _ = 16 * (M : ℝ) ^ 4 := by ring
  have h6 : ((K * (M + 3) ^ 4 : ℕ) : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by
    push_cast
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ 4 := by positivity
    calc (K : ℝ) * ((M : ℝ) + 3) ^ 4 ≤ (K : ℝ) * (16 * (M : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left h4 hK0
      _ ≤ ((K : ℝ) + 1) * (16 * (M : ℝ) ^ 4) := by nlinarith
      _ = (M : ℝ) ^ 4 * (16 * ((K : ℝ) + 1)) := by ring
      _ ≤ 2 ^ M := h1.le
  exact_mod_cast h6

/-- `0 ≤ log log u ≤ M + 2` when `3 ≤ u < 2^(2·2^M + 2)`. -/
theorem loglog_le {u M : ℕ} (hu3 : 3 ≤ u) (hu : u < 2 ^ (2 * 2 ^ M + 2)) :
    0 ≤ Real.log (Real.log u) ∧ Real.log (Real.log u) ≤ M + 2 := by
  have hu3R : (3 : ℝ) ≤ u := by exact_mod_cast hu3
  have hupos : (0 : ℝ) < u := by linarith
  have hu_pow : (u : ℝ) < (2 : ℝ) ^ (2 * 2 ^ M + 2) := by exact_mod_cast hu
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp : Real.exp 1 ≤ (u : ℝ) := by
    have h1 := Real.exp_one_lt_d9
    linarith
  have hlogu1 : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hupos).mpr hexp
  have hm4 : ((2 * 2 ^ M + 2 : ℕ) : ℝ) ≤ 2 ^ (M + 2) := by
    have : 2 * 2 ^ M + 2 ≤ 2 ^ (M + 2) := by
      have h1 := Nat.one_le_two_pow (n := M)
      have e : 2 ^ (M + 2) = 4 * 2 ^ M := by rw [pow_add]; ring
      omega
    exact_mod_cast this
  have hlogu : Real.log u < 2 ^ (M + 2) := by
    have h1 : Real.log u < Real.log ((2 : ℝ) ^ (2 * 2 ^ M + 2)) := Real.log_lt_log hupos hu_pow
    rw [Real.log_pow] at h1
    have h2 : ((2 * 2 ^ M + 2 : ℕ) : ℝ) * Real.log 2 ≤ 2 ^ (M + 2) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hm4 hlog2pos.le
    have h3 : (2 : ℝ) ^ (M + 2) * Real.log 2 ≤ 2 ^ (M + 2) :=
      mul_le_of_le_one_right (by positivity) hlog2.le
    linarith
  refine ⟨Real.log_nonneg hlogu1, ?_⟩
  have h1 : Real.log (Real.log u) < Real.log ((2 : ℝ) ^ (M + 2)) :=
    Real.log_lt_log (by linarith) hlogu
  rw [Real.log_pow] at h1
  have h2 : ((M + 2 : ℕ) : ℝ) * Real.log 2 ≤ ((M + 2 : ℕ) : ℝ) :=
    mul_le_of_le_one_right (by positivity) hlog2.le
  push_cast at h1 h2
  linarith

/-! ## The ω half -/

set_option maxHeartbeats 400000 in
theorem omega_half :
    Clusters (fun n : ℕ => n.primeFactors.card) (fun n : ℕ => Real.log (Real.log n)) := by
  intro A C
  set a : ℕ := ⌈|A|⌉₊ with ha_def
  set c : ℕ := ⌈|C|⌉₊ + 1 with hc_def
  set E : ℕ := c * (a + 2) + 2 with hE
  obtain ⟨M0, hM0⟩ := eventually_poly_le (2 * E ^ 4)
  rw [Filter.frequently_atTop]
  intro N0
  set M := max M0 N0 + 1 with hM_def
  have hM1 : 1 ≤ M := by omega
  have hkey : 2 * E ^ 4 * (M + 3) ^ 4 ≤ 2 ^ M := hM0 M (by omega)
  set m : ℕ := 2 ^ M with hm
  have hMm : M < m := Nat.lt_two_pow_self
  have hm2 : 2 ≤ m := by
    have : 2 ^ 1 ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM1
    simpa [hm] using this
  set θ := 2 * M + 4 with hθ
  set h := a * (M + 2) + θ + 2 with hh
  set J := c * h with hJdef
  set N := (J + 1) * (J + 2) with hN
  set T := 2 ^ m with hT
  set k := m + 2 with hk
  have hc1 : 1 ≤ c := by omega
  have hJ1 : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  -- size bounds from `hkey`
  have hhle : h ≤ (a + 2) * (M + 3) := by
    have e : (a + 2) * (M + 3) = a * (M + 2) + a + 2 * M + 6 := by ring
    omega
  have hJE : J + 2 ≤ E * (M + 3) := by
    have h1 : J ≤ c * ((a + 2) * (M + 3)) := Nat.mul_le_mul_left c hhle
    have e : E * (M + 3) = c * ((a + 2) * (M + 3)) + 2 * (M + 3) := by rw [hE]; ring
    omega
  have hJ4 : 2 * (J + 2) ^ 4 ≤ m := by
    have h1 : (J + 2) ^ 4 ≤ (E * (M + 3)) ^ 4 := Nat.pow_le_pow_left hJE 4
    have e : 2 * (E * (M + 3)) ^ 4 = 2 * E ^ 4 * (M + 3) ^ 4 := by ring
    omega
  have hJm : J < m := by
    have : J < (J + 2) ^ 4 := by
      have h1 : J + 2 ≤ (J + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    omega
  have hNJ : N * (N + J) ≤ m := by
    have h1 : N ≤ (J + 2) * (J + 2) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have h2 : N + J ≤ 2 * ((J + 2) * (J + 2)) := by
      have h3 : J + 2 ≤ (J + 2) * (J + 2) := Nat.le_mul_self (J + 2)
      omega
    calc N * (N + J) ≤ ((J + 2) * (J + 2)) * (2 * ((J + 2) * (J + 2))) := Nat.mul_le_mul h1 h2
      _ = 2 * (J + 2) ^ 4 := by ring
      _ ≤ m := hJ4
  have hPBT : (2 ^ N * (J + 1)) ^ N ≤ T := by
    have h1 : J + 1 ≤ 2 ^ J := Nat.lt_two_pow_self
    calc (2 ^ N * (J + 1)) ^ N ≤ (2 ^ N * 2 ^ J) ^ N :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h1) N
      _ = 2 ^ (N * (N + J)) := by rw [← pow_add, ← pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hNJ
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hk2 : 2 ^ k = T * 4 := by rw [hk, pow_add, hT]; norm_num
  have hD : (2 ^ N * (J + 1)) ^ N * (2 * T + 1) ≤ 2 ^ k * 2 ^ k := by
    rw [hk2]
    calc (2 ^ N * (J + 1)) ^ N * (2 * T + 1) ≤ T * (2 * T + 1) := Nat.mul_le_mul_right _ hPBT
      _ ≤ T * 4 * (T * 4) := by
          have h1 : T ≤ T * T := Nat.le_mul_self T
          have e2 : T * (2 * T + 1) = 2 * (T * T) + T := by ring
          have e3 : T * 4 * (T * 4) = 16 * (T * T) := by ring
          omega
  have hunion : J * (2 * (T * (k + 1) + 2 ^ k)) < T * 2 ^ (θ + 1) := by
    have e1 : J * (2 * (T * (k + 1) + 2 ^ k)) = T * (2 * (J * (m + 7))) := by rw [hk2, hk]; ring
    have e2 : 2 ^ (θ + 1) = 32 * (m * m) := by
      rw [hθ, hm, show 2 * M + 4 + 1 = 5 + M + M by ring, pow_add, pow_add]
      norm_num
      ring
    have h1 : J * (m + 7) < m * (m + 7) := Nat.mul_lt_mul_of_pos_right hJm (by omega)
    have h2 : m * (m + 7) ≤ m * (8 * m) := Nat.mul_le_mul_left m (by omega)
    have e3 : m * (8 * m) = 8 * (m * m) := by ring
    have h3 : 2 * (J * (m + 7)) < 32 * (m * m) := by omega
    rw [e1, e2]
    exact Nat.mul_lt_mul_of_pos_left h3 (by omega)
  have hmT : m < T := Nat.lt_two_pow_self
  have hJT : J < T := lt_trans hJm hmT
  obtain ⟨u, hTu, hub, hω⟩ := construction J θ T k hJ1 hJT hD hunion
  have hu_lt : u < T * (2 * T + 1) := lt_of_lt_of_le hub (Nat.mul_le_mul_right _ hPBT)
  have hT4 : 4 ≤ T := by
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
    simpa [hT] using this
  have hu3 : 3 ≤ u := by omega
  refine ⟨u, ?_, (h : ℝ), ?_, ?_⟩
  · omega
  · -- `A log log u ≤ h`
    have hTT : T * (2 * T + 1) ≤ 2 ^ (2 * m + 2) := by
      have e : 2 ^ (2 * m + 2) = T * T * 4 := by rw [hT, pow_add, two_mul, pow_add]; norm_num
      rw [e]
      have h1 : T ≤ T * T := Nat.le_mul_self T
      have e2 : T * (2 * T + 1) = 2 * (T * T) + T := by ring
      have e3 : T * T * 4 = 4 * (T * T) := by ring
      omega
    obtain ⟨hLL0, hLL⟩ := loglog_le hu3 (lt_of_lt_of_le hu_lt hTT)
    have hA : |A| ≤ (a : ℝ) := Nat.le_ceil _
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hhR : (a : ℝ) * ((M : ℝ) + 2) ≤ (h : ℝ) := by
      have : a * (M + 2) ≤ h := by omega
      exact_mod_cast this
    calc A * Real.log (Real.log u) ≤ |A| * Real.log (Real.log u) :=
          mul_le_mul_of_nonneg_right (le_abs_self A) hLL0
      _ ≤ (a : ℝ) * Real.log (Real.log u) := mul_le_mul_of_nonneg_right hA hLL0
      _ ≤ (a : ℝ) * ((M : ℝ) + 2) := mul_le_mul_of_nonneg_left hLL ha0
      _ ≤ (h : ℝ) := hhR
  · -- `C h ≤ count`
    have hcount : J ≤ count (fun n : ℕ => n.primeFactors.card) u (h : ℝ) := by
      apply le_count _ u J _ (lt_of_lt_of_le hJT hTu)
      intro j hj
      obtain ⟨hlo, hhi⟩ := hω j hj
      have hjJ : j ≤ J := (mem_Icc.mp hj).2
      have hju : j < u := by omega
      have n1 : u < u - j + (u - j).primeFactors.card := by omega
      have n2 : u - j + (u - j).primeFactors.card < u + h := by omega
      constructor
      · exact_mod_cast n1
      · exact_mod_cast n2
    have hC : |C| ≤ (c : ℝ) := by
      have h1 : |C| ≤ (⌈|C|⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈|C|⌉₊ : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.le_succ _
      exact le_trans h1 h2
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have hJR : (J : ℝ) = (c : ℝ) * (h : ℝ) := by rw [hJdef]; push_cast; ring
    calc C * (h : ℝ) ≤ |C| * (h : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self C) hh0
      _ ≤ (c : ℝ) * (h : ℝ) := mul_le_mul_of_nonneg_right hC hh0
      _ = (J : ℝ) := hJR.symm
      _ ≤ (count (fun n : ℕ => n.primeFactors.card) u (h : ℝ) : ℝ) := by exact_mod_cast hcount

end E122Omega

section T4Kit

open Finset ArithmeticFunction Real Complex

/- Adapted from Bombieri–Vinogradov in Lean, by Jonas Whidden (@kimihiro64),
commit 7a1748306e026825ed6a5555516cc2f28989b2ac, used under Apache-2.0.
The character lifting bound and the maximal endpoint estimate come from the
CharacterReduction and CenteredPsiMax modules. -/
section
noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.LargeSieve


def primitiveCharacters (q : Nat) : Finset (DirichletCharacter Complex q) := by
  classical
  exact univ.filter DirichletCharacter.IsPrimitive


end BombieriVinogradov.LargeSieve
end

section
noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.VaughanMeanValue

open BombieriVinogradov.LargeSieve


def psiCharacterSum (y q : Nat) (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Icc 1 y,
    (vonMangoldt n : Complex) * chi (n : ZMod q)


def maximalPsiNorm (x : Real) {q : Nat}
    (chi : DirichletCharacter Complex q) : Real :=
  (range (⌊x⌋₊ + 1)).sup' (by simp) fun y => ‖psiCharacterSum y q chi‖


end BombieriVinogradov.VaughanMeanValue
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def nonprincipalPrimitiveMaximalSum (X : Real) (q : Nat) : Real :=
  Finset.sum ((LargeSieve.primitiveCharacters q).erase 1)
    (fun chi => VaughanMeanValue.maximalPsiNorm X chi)


noncomputable def primitiveConductorMean (X : Real) (Q : Nat) : Real :=
  Finset.sum (Icc 1 Q)
    (fun d => nonprincipalPrimitiveMaximalSum X d / (d.totient : Real))

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def psiGlobal (x : Nat) : Real :=
  Finset.sum (Icc 1 x) vonMangoldt


noncomputable def psiProgression (x N : Nat) (a : ZMod N) : Real :=
  Finset.sum (Icc 1 x)
    (fun n => if a = (n : ZMod N) then vonMangoldt n else 0)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def maximalWeightedDiscrepancy (X : Real) (q : Nat) : Real :=
  iSup (fun a : Units (ZMod q) => iSup (fun y : Fin (Nat.floor X + 1) =>
    abs (psiProgression y.val q (a : ZMod q) - psiGlobal y.val / (q.totient : Real))))


noncomputable def averageWeightedDiscrepancy (X : Real) (Q : Nat) : Real :=
  Finset.sum (Icc 1 Q) (maximalWeightedDiscrepancy X)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_le_maximalPsiNorm {X : Real} {y q : Nat}
    (chi : _root_.DirichletCharacter Complex q) (hy : y <= Nat.floor X) :
    norm (psiCharacterSum y q chi) <= maximalPsiNorm X chi := by
  unfold maximalPsiNorm
  exact le_sup' (fun n => norm (psiCharacterSum n q chi))
    (mem_range.mpr (Nat.lt_succ_of_le hy))

theorem maximalPsiNorm_nonneg (X : Real) {q : Nat}
    (chi : _root_.DirichletCharacter Complex q) : 0 <= maximalPsiNorm X chi :=
  (norm_nonneg (psiCharacterSum 0 q chi)).trans
    (norm_psiCharacterSum_le_maximalPsiNorm chi (Nat.zero_le _))

end BombieriVinogradov.VaughanMeanValue
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem nonprincipalPrimitiveMaximalSum_nonneg (X : Real) (q : Nat) :
    0 <= nonprincipalPrimitiveMaximalSum X q := by
  unfold nonprincipalPrimitiveMaximalSum
  exact sum_nonneg (fun chi _ => VaughanMeanValue.maximalPsiNorm_nonneg X chi)


end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov

theorem divisorSigma_pair_inj (Q : Nat) :
    Set.InjOn (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2))
      (Finset.sigma (Icc 1 Q) Nat.divisors : Set (Sigma (fun _ : Nat => Nat))) := by
  intro p hp q hq h
  have hDivisor : p.2 = q.2 := congrArg Prod.fst h
  have hQuotient : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd h
  have hpDvd := Nat.dvd_of_mem_divisors (mem_sigma.mp hp).2
  have hqDvd := Nat.dvd_of_mem_divisors (mem_sigma.mp hq).2
  have hLevel : p.1 = q.1 := by
    calc
      p.1 = p.2 * (p.1 / p.2) := (Nat.mul_div_cancel' hpDvd).symm
      _ = q.2 * (q.1 / q.2) := by rw [hQuotient, hDivisor]
      _ = q.1 := Nat.mul_div_cancel' hqDvd
  exact Sigma.ext hLevel (heq_of_eq hDivisor)

theorem divisorSigma_pair_mem_product {Q : Nat} (p : Sigma (fun _ : Nat => Nat))
    (hp : (Finset.sigma (Icc 1 Q) Nat.divisors :
      Set (Sigma (fun _ : Nat => Nat))) p) :
    ((Icc 1 Q).product (Icc 1 Q) : Set (Prod Nat Nat))
      (Prod.mk p.2 (p.1 / p.2)) := by
  have hData := mem_sigma.mp hp
  have hRange := mem_Icc.mp hData.1
  have hLevelPos := Nat.lt_of_lt_of_le Nat.zero_lt_one hRange.1
  have hDvd := Nat.dvd_of_mem_divisors hData.2
  have hDivisorPos := Nat.pos_of_mem_divisors hData.2
  have hDivisorLe := Nat.le_of_dvd hLevelPos hDvd
  exact mem_product.mpr (And.intro
    (mem_Icc.mpr (And.intro (Nat.succ_le_iff.mpr hDivisorPos)
      (hDivisorLe.trans hRange.2)))
    (mem_Icc.mpr (And.intro
      (Nat.succ_le_iff.mpr (Nat.div_pos hDivisorLe hDivisorPos))
      ((Nat.div_le_self p.1 p.2).trans hRange.2))))

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem sum_divisors_le_sum_product (Q : Nat) (h g : Nat -> Nat -> Real)
    (hBound : forall n d : Nat, (Icc 1 Q : Set Nat) n ->
      (n.divisors : Set Nat) d -> h n d <= g d (n / d))
    (hNonneg : forall a b : Nat, (Icc 1 Q : Set Nat) a ->
      (Icc 1 Q : Set Nat) b -> 0 <= g a b) :
    Finset.sum (Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) <=
      Finset.sum (Icc 1 Q) (fun a => Finset.sum (Icc 1 Q) (g a)) := by
  calc
    Finset.sum (Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) =
        Finset.sum (Finset.sigma (Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2) :=
      (sum_sigma (Icc 1 Q) Nat.divisors
        (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2)).symm
    _ <= Finset.sum (Finset.sigma (Icc 1 Q) Nat.divisors)
        (fun p : Sigma (fun _ : Nat => Nat) => g p.2 (p.1 / p.2)) :=
      sum_le_sum (fun p hp =>
        hBound p.1 p.2 (mem_sigma.mp hp).1 (mem_sigma.mp hp).2)
    _ = Finset.sum ((Finset.sigma (Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => g z.1 z.2) :=
      (sum_image (f := fun z : Prod Nat Nat => g z.1 z.2) (divisorSigma_pair_inj Q)).symm
    _ <= Finset.sum ((Icc 1 Q).product (Icc 1 Q))
        (fun z => g z.1 z.2) :=
      sum_le_sum_of_subset_of_nonneg
        (image_subset_iff.mpr (fun p hp => divisorSigma_pair_mem_product p hp))
        (fun z hz _ => hNonneg z.1 z.2 (mem_product.mp hz).1
          (mem_product.mp hz).2)
    _ = Finset.sum (Icc 1 Q) (fun a => Finset.sum (Icc 1 Q) (g a)) :=
      sum_product (Icc 1 Q) (Icc 1 Q) (fun z : Prod Nat Nat => g z.1 z.2)

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem one_div_nat_eq_divisor_reciprocal_product {n d : Nat} (hd : Dvd.dvd d n) :
    1 / (n : Real) = 1 / (d : Real) * (1 / ((n / d : Nat) : Real)) := by
  rw [one_div_mul_one_div, <- Nat.cast_mul, Nat.mul_div_cancel' hd]

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem sum_divisor_card_div_le_sum_one_div_sq (Q : Nat) :
    Finset.sum (Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) <=
      (Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  have hExpand :
      Finset.sum (Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) =
        Finset.sum (Finset.sigma (Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := by
    rw [sum_sigma (Icc 1 Q) Nat.divisors
      (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real))]
    apply sum_congr rfl
    intro n _hn
    change (n.divisors.card : Real) / (n : Real) =
      Finset.sum n.divisors (fun _ => 1 / (n : Real))
    rw [sum_const, nsmul_eq_mul]
    ring
  have hSubset : forall z : Prod Nat Nat,
      ((Finset.sigma (Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)) :
          Set (Prod Nat Nat)) z ->
      ((Icc 1 Q).product (Icc 1 Q) : Set (Prod Nat Nat)) z := by
    intro z hz
    have hData := mem_image.mp hz
    rw [<- hData.choose_spec.2]
    exact divisorSigma_pair_mem_product hData.choose hData.choose_spec.1
  calc
    Finset.sum (Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) =
        Finset.sum (Finset.sigma (Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := hExpand
    _ = Finset.sum ((Finset.sigma (Icc 1 Q) Nat.divisors).image
          (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) := by
      rw [sum_image (divisorSigma_pair_inj Q)]
      apply sum_congr rfl
      intro p hp
      exact one_div_nat_eq_divisor_reciprocal_product
        (Nat.dvd_of_mem_divisors (mem_sigma.mp hp).2)
    _ <= Finset.sum ((Icc 1 Q).product (Icc 1 Q))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) :=
      sum_le_sum_of_subset_of_nonneg hSubset (fun z _ _ =>
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg z.1))
          (one_div_nonneg.mpr (Nat.cast_nonneg z.2)))
    _ = Finset.sum (Icc 1 Q) (fun a => Finset.sum (Icc 1 Q)
        (fun b => 1 / (a : Real) * (1 / (b : Real)))) :=
      sum_product (Icc 1 Q) (Icc 1 Q)
        (fun z : Prod Nat Nat => 1 / (z.1 : Real) * (1 / (z.2 : Real)))
    _ = (Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
      rw [<- sum_mul_sum]
      ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis

theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov

theorem le_totient_mul_card_divisors {n : Nat} (hn : 0 < n) :
    n <= n.totient * n.divisors.card := by
  calc
    n = Finset.sum n.divisors Nat.totient := (Nat.sum_totient n).symm
    _ <= Finset.sum n.divisors (fun _ => n.totient) :=
      sum_le_sum (fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    _ = n.totient * n.divisors.card := by
      rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem one_div_totient_le_divisor_card_div {n : Nat} (hn : 0 < n) :
    1 / (n.totient : Real) <= (n.divisors.card : Real) / (n : Real) := by
  have hnReal : (0 : Real) < (n : Real) := Nat.cast_pos.mpr hn
  have hPhi : (0 : Real) < (n.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hCast : (n : Real) <= ((n.totient * n.divisors.card : Nat) : Real) :=
    Nat.cast_le.mpr (le_totient_mul_card_divisors hn)
  rw [Nat.cast_mul] at hCast
  have hFirst := div_le_div_of_nonneg_right hCast hPhi.le
  have hCancel :
      ((n.totient : Real) * (n.divisors.card : Real)) / (n.totient : Real) =
        (n.divisors.card : Real) := by field_simp
  rw [hCancel] at hFirst
  have hSecond := div_le_div_of_nonneg_right hFirst hnReal.le
  have hNormalize :
      (n : Real) / (n.totient : Real) / (n : Real) = 1 / (n.totient : Real) := by field_simp
  rw [hNormalize] at hSecond
  exact hSecond

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem sum_one_div_totient_le_sum_one_div_sq (Q : Nat) :
    Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  calc
    Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        Finset.sum (Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) :=
      sum_le_sum (fun n hn => one_div_totient_le_divisor_card_div
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hn).1))
    _ <= (Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_divisor_card_div_le_sum_one_div_sq Q

theorem sum_one_div_totient_le_one_add_log_sq (Q : Nat) :
    Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (1 + Real.log (Q : Real)) ^ 2 := by
  have hUpper := RealAnalysis.sum_one_div_Icc_le_one_add_log Q
  have hNonneg : 0 <= Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n : Real)) :=
    sum_nonneg (fun n _ => one_div_nonneg.mpr (Nat.cast_nonneg n))
  have hSquare :
      Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n : Real)) *
        Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      (1 + Real.log (Q : Real)) * (1 + Real.log (Q : Real)) :=
    (mul_le_mul_of_nonneg_right hUpper hNonneg).trans
      (mul_le_mul_of_nonneg_left hUpper (hNonneg.trans hUpper))
  calc
    Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        (Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_one_div_totient_le_sum_one_div_sq Q
    _ = Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n : Real)) *
        Finset.sum (Icc 1 Q) (fun n : Nat => 1 / (n : Real)) := by ring
    _ <= (1 + Real.log (Q : Real)) * (1 + Real.log (Q : Real)) := hSquare
    _ = (1 + Real.log (Q : Real)) ^ 2 := by ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem one_div_totient_mul_le_product {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    1 / ((a * b).totient : Real) <=
      1 / (a.totient : Real) * (1 / (b.totient : Real)) := by
  have hPositive : (0 : Real) < (a.totient : Real) * (b.totient : Real) :=
    mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr ha))
      (Nat.cast_pos.mpr (Nat.totient_pos.mpr hb))
  have hCast : ((a.totient * b.totient : Nat) : Real) <= ((a * b).totient : Real) :=
    Nat.cast_le.mpr (Nat.totient_super_multiplicative a b)
  rw [Nat.cast_mul] at hCast
  calc
    1 / ((a * b).totient : Real) <= 1 / ((a.totient : Real) * (b.totient : Real)) :=
      one_div_le_one_div_of_le hPositive hCast
    _ = 1 / (a.totient : Real) * (1 / (b.totient : Real)) :=
      (one_div_mul_one_div (a := (a.totient : Real)) (b := (b.totient : Real))).symm

theorem div_totient_le_divisor_quotient_weight {n d : Nat}
    (hn : 0 < n) (hd : Dvd.dvd d n) (hdPos : 0 < d) (w : Real) (hw : 0 <= w) :
    w / (n.totient : Real) <=
      w / (d.totient : Real) * (1 / ((n / d).totient : Real)) := by
  have hQuotientPos := Nat.div_pos (Nat.le_of_dvd hn hd) hdPos
  have hWeight := one_div_totient_mul_le_product hdPos hQuotientPos
  rw [Nat.mul_div_cancel' hd] at hWeight
  calc
    w / (n.totient : Real) = w * (1 / (n.totient : Real)) := by ring
    _ <= w * (1 / (d.totient : Real) * (1 / ((n / d).totient : Real))) :=
      mul_le_mul_of_nonneg_left hWeight hw
    _ = w / (d.totient : Real) * (1 / ((n / d).totient : Real)) := by ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov


theorem sum_weighted_divisors_div_totient_le_product (Q : Nat) (F : Nat -> Real)
    (hF : forall n, 0 <= F n) :
    Finset.sum (Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
      (Finset.sum (Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        Finset.sum (Icc 1 Q) (fun k => 1 / (k.totient : Real)) := by
  calc
    Finset.sum (Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) =
        Finset.sum (Icc 1 Q)
          (fun n => Finset.sum n.divisors (fun d => F d / (n.totient : Real))) :=
      sum_congr rfl (fun n _ => sum_div n.divisors F (n.totient : Real))
    _ <= Finset.sum (Icc 1 Q) (fun d => Finset.sum (Icc 1 Q)
        (fun k => F d / (d.totient : Real) * (1 / (k.totient : Real)))) :=
      sum_divisors_le_sum_product Q
        (fun n d => F d / (n.totient : Real))
        (fun d k => F d / (d.totient : Real) * (1 / (k.totient : Real)))
        (fun n d hn hd => div_totient_le_divisor_quotient_weight
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hn).1)
          (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_mem_divisors hd) (F d) (hF d))
        (fun a b _ _ => mul_nonneg (div_nonneg (hF a) (Nat.cast_nonneg a.totient))
          (one_div_nonneg.mpr (Nat.cast_nonneg b.totient)))
    _ = (Finset.sum (Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        Finset.sum (Icc 1 Q) (fun k => 1 / (k.totient : Real)) :=
      (sum_mul_sum (Icc 1 Q) (Icc 1 Q)
        (fun d => F d / (d.totient : Real)) (fun k => 1 / (k.totient : Real))).symm


theorem sum_weighted_divisors_div_totient_le_log_sq (Q : Nat) (F : Nat -> Real)
    (hF : forall n, 0 <= F n) :
    Finset.sum (Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
      (1 + Real.log Q) ^ 2 *
        Finset.sum (Icc 1 Q) (fun d => F d / (d.totient : Real)) := by
  have hNonneg : 0 <=
      Finset.sum (Icc 1 Q) (fun d => F d / (d.totient : Real)) :=
    sum_nonneg (fun d _ => div_nonneg (hF d) (Nat.cast_nonneg d.totient))
  calc
    Finset.sum (Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
        (Finset.sum (Icc 1 Q) (fun d => F d / (d.totient : Real))) *
          Finset.sum (Icc 1 Q) (fun k => 1 / (k.totient : Real)) :=
      sum_weighted_divisors_div_totient_le_product Q F hF
    _ <= (Finset.sum (Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        (1 + Real.log Q) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_one_div_totient_le_one_add_log_sq Q) hNonneg
    _ = (1 + Real.log Q) ^ 2 *
        Finset.sum (Icc 1 Q) (fun d => F d / (d.totient : Real)) :=
      mul_comm _ _

end BombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_log_mul_log_div_log_two_le (Q : Nat) {X : Real} (hX : 1 <= X) :
    Finset.sum (Icc 1 Q)
        (fun q => Real.log q * Real.log X / Real.log (2 : Real)) <=
      (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by
  have hLogX : 0 <= Real.log X := log_nonneg hX
  have hLogTwo : 0 <= Real.log (2 : Real) := log_nonneg (by norm_num)
  calc
    Finset.sum (Icc 1 Q)
        (fun q => Real.log q * Real.log X / Real.log (2 : Real)) <=
        Finset.sum (Icc 1 Q)
          (fun _ => Real.log Q * Real.log X / Real.log (2 : Real)) := by
      apply sum_le_sum
      intro q hq
      have hqPos : 0 < q :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hq).1
      have hCast : (q : Real) <= (Q : Real) :=
        Nat.cast_le.mpr (mem_Icc.mp hq).2
      have hLog : Real.log q <= Real.log Q :=
        log_le_log (Nat.cast_pos.mpr hqPos) hCast
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLog hLogX) hLogTwo
    _ = (Q : Real) * (Real.log Q * Real.log X / Real.log (2 : Real)) := by
      rw [sum_const, nsmul_eq_mul]
      simp
    _ = (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem psiGlobal_zero : psiGlobal 0 = 0 := by
  simp [psiGlobal]

theorem psiProgression_zero (N : Nat) (a : ZMod N) : psiProgression 0 N a = 0 := by
  simp [psiProgression]

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis

theorem log_mul_log_nat_le_of_le_floor {N y : Nat} {X : Real}
    (hX : 0 <= X) (hy : 0 < y) (hyX : y <= Nat.floor X) :
    Real.log N * Real.log y / Real.log (2 : Real) <=
      Real.log N * Real.log X / Real.log (2 : Real) := by
  have hLog := log_le_log (Nat.cast_pos.mpr hy)
    ((Nat.cast_le.mpr hyX).trans (Nat.floor_le hX))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hLog (log_natCast_nonneg N))
    (log_pos (by norm_num : (1 : Real) < 2)).le

theorem log_mul_log_div_log_two_nonneg (N : Nat) {X : Real} (hX : 1 <= X) :
    0 <= Real.log N * Real.log X / Real.log (2 : Real) :=
  div_nonneg (mul_nonneg (log_natCast_nonneg N) (log_nonneg hX))
    (log_pos (by norm_num : (1 : Real) < 2)).le

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.DirichletCharacter


theorem primitiveCharacter_ne_one_of_ne_one {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    chi.primitiveCharacter ≠ 1 := by
  intro hprimitive
  apply hchi
  rw [← chi.changeLevel_primitiveCharacter, hprimitive]
  simp

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem primitive_sigma_eq_of_lift_eq {d e N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (he : Dvd.dvd e N)
    (chi : _root_.DirichletCharacter Complex d) (psi : _root_.DirichletCharacter Complex e)
    (hchi : chi.IsPrimitive) (hpsi : psi.IsPrimitive)
    (h : _root_.DirichletCharacter.changeLevel hd chi =
      _root_.DirichletCharacter.changeLevel he psi) :
    (Sigma.mk d chi : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) =
      Sigma.mk e psi := by
  have hConductor := congrArg
    (fun eta : _root_.DirichletCharacter Complex N => eta.conductor) h
  rw [_root_.DirichletCharacter.conductor_changeLevel,
    _root_.DirichletCharacter.conductor_changeLevel] at hConductor
  rw [(_root_.DirichletCharacter.isPrimitive_def chi).mp hchi,
    (_root_.DirichletCharacter.isPrimitive_def psi).mp hpsi] at hConductor
  subst e
  have hChar := _root_.DirichletCharacter.changeLevel_injective hd h
  cases hChar
  rfl

theorem primitiveCharacter_sigma_changeLevel_eq {d N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (chi : _root_.DirichletCharacter Complex d)
    (hchi : chi.IsPrimitive) :
    (Sigma.mk (_root_.DirichletCharacter.changeLevel hd chi).conductor
      (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter :
        Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) = Sigma.mk d chi := by
  exact primitive_sigma_eq_of_lift_eq
    (_root_.DirichletCharacter.changeLevel hd chi).conductor_dvd_level hd
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter chi
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter_isPrimitive hchi
    (_root_.DirichletCharacter.changeLevel hd chi).changeLevel_primitiveCharacter

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem sum_nonprincipal_eq_sum_primitive_conductors {N : Nat} [NeZero N]
    (F : (q : Nat) -> _root_.DirichletCharacter Complex q -> Real) :
    Finset.sum (univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => F chi.conductor chi.primitiveCharacter) =
    Finset.sum N.divisors (fun q =>
      Finset.sum ((LargeSieve.primitiveCharacters q).erase 1) (F q)) := by
  symm
  rw [sum_sigma']
  refine sum_bij
    (fun p hp => _root_.DirichletCharacter.changeLevel
      (Nat.dvd_of_mem_divisors (mem_sigma.mp hp).1) p.2)
    ?mem ?inj ?surj ?weight
  case mem =>
    intro p hp
    have hChar := (mem_erase.mp (mem_sigma.mp hp).2).1
    apply mem_erase.mpr
    exact And.intro
      (fun h => hChar ((_root_.DirichletCharacter.changeLevel_eq_one_iff _).mp h))
      (mem_univ _)
  case inj =>
    intro p hp q hq h
    exact primitive_sigma_eq_of_lift_eq _ _ p.2 q.2
      (mem_filter.mp (mem_erase.mp (mem_sigma.mp hp).2).2).2
      (mem_filter.mp (mem_erase.mp (mem_sigma.mp hq).2).2).2 h
  case surj =>
    intro chi hchi
    exact Exists.intro (Sigma.mk chi.conductor chi.primitiveCharacter)
      (Exists.intro (mem_sigma.mpr (And.intro
        (Nat.mem_divisors.mpr (And.intro chi.conductor_dvd_level (NeZero.ne N)))
        (mem_erase.mpr (And.intro
          (primitiveCharacter_ne_one_of_ne_one chi (mem_erase.mp hchi).1)
          (mem_filter.mpr (And.intro (mem_univ _)
            chi.primitiveCharacter_isPrimitive)))))) chi.changeLevel_primitiveCharacter)
  case weight =>
    intro p hp
    exact (congrArg (fun z : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q) =>
      F z.1 z.2) (primitiveCharacter_sigma_changeLevel_eq
        (Nat.dvd_of_mem_divisors (mem_sigma.mp hp).1) p.2
        (mem_filter.mp (mem_erase.mp (mem_sigma.mp hp).2).2).2)).symm

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem card_nonprincipal_add_one_eq_totient {N : Nat} [NeZero N] :
    (univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 = N.totient := by
  have hCard := card_erase_add_one
    (mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [card_univ, <- Nat.card_eq_fintype_card,
    _root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex N] at hCard
  exact hCard

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov

theorem exists_primeFactor_pow_with_log_bound
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    exists p k : Nat, And ((N.primeFactors : Set Nat) p)
      (And (0 < k) (And (k <= Nat.log 2 x) (n = p ^ k))) := by
  have hWitness := (isPrimePow_nat_iff_bounded_log n).mp hPrimePow
  let k : Nat := hWitness.choose
  have hkBound : k <= Nat.log 2 n := hWitness.choose_spec.1
  have hkPos : 0 < k := hWitness.choose_spec.2.1
  have hPrimeWitness : exists p : Nat,
      And (p <= n) (And (n = p ^ k) (Nat.Prime p)) := hWitness.choose_spec.2.2
  let p : Nat := hPrimeWitness.choose
  have hPower : n = p ^ k := hPrimeWitness.choose_spec.2.1
  have hPrime : Nat.Prime p := hPrimeWitness.choose_spec.2.2
  have hDiv : Dvd.dvd p N := by
    by_cases h : Dvd.dvd p N
    case pos => exact h
    case neg =>
      have hCoprime : Nat.Coprime p N := hPrime.coprime_iff_not_dvd.mpr h
      have hPowerCoprime : Nat.Coprime (p ^ k) N := hCoprime.pow_left k
      have hNCoprime : Nat.Coprime n N := by
        rw [hPower]
        exact hPowerCoprime
      exact False.elim (hBad hNCoprime)
  have hpMem : (N.primeFactors : Set Nat) p :=
    Nat.mem_primeFactors.mpr (And.intro hPrime (And.intro hDiv hN))
  have hLogMono : Nat.log 2 n <= Nat.log 2 x := Nat.log_mono_right hn
  exact Exists.intro p (Exists.intro k
    (And.intro hpMem (And.intro hkPos (And.intro (hkBound.trans hLogMono) hPower))))

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem badPrimePower_dvd_level_pow_log
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    Dvd.dvd n (N ^ Nat.log 2 x) := by
  have hWitness := exists_primeFactor_pow_with_log_bound hN hn hBad hPrimePow
  let p : Nat := hWitness.choose
  let k : Nat := hWitness.choose_spec.choose
  have hData := hWitness.choose_spec.choose_spec
  have hDiv : Dvd.dvd p N := (Nat.mem_primeFactors.mp hData.1).2.1
  have hExponent : k <= Nat.log 2 x := hData.2.2.1
  have hPower : n = p ^ k := hData.2.2.2
  have hPowerDiv : Dvd.dvd (p ^ k) (N ^ Nat.log 2 x) :=
    pow_dvd_pow_of_dvd_of_le hDiv hExponent
  rw [hPower]
  exact hPowerDiv

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem nonCoprimeMangoldtSum_le_natLog_mul_log
    {N : Nat} (hN : Ne N 0) (x : Nat) :
    Finset.sum ((Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      vonMangoldt <=
        (Nat.log 2 x : Real) * Real.log N := by
  classical
  let s : Finset Nat := (Icc 1 x).filter (fun n => Not (Nat.Coprime n N))
  have hPowerNe : Ne (N ^ Nat.log 2 x) 0 := pow_ne_zero _ hN
  have hCover : forall n : Nat,
      (s.filter (fun m => Ne (vonMangoldt m) 0) : Set Nat) n ->
        ((N ^ Nat.log 2 x).divisors : Set Nat) n := by
    intro n hn
    have hNonzeroData :
        And ((s : Set Nat) n) (Ne (vonMangoldt n) 0) :=
      (mem_filter (s := s) (a := n)
        (p := fun m : Nat => Ne (vonMangoldt m) 0)).mp hn
    have hBadData :
        And ((Icc 1 x : Set Nat) n) (Not (Nat.Coprime n N)) :=
      (mem_filter (s := Icc 1 x) (a := n)
        (p := fun m : Nat => Not (Nat.Coprime m N))).mp hNonzeroData.1
    have hnLe : n <= x := (mem_Icc.mp hBadData.1).2
    have hDiv := badPrimePower_dvd_level_pow_log hN hnLe hBadData.2
      (vonMangoldt_ne_zero_iff.mp hNonzeroData.2)
    exact Nat.mem_divisors.mpr (And.intro hDiv hPowerNe)
  change Finset.sum s vonMangoldt <= _
  calc
    Finset.sum s vonMangoldt =
        Finset.sum (s.filter (fun n => Ne (vonMangoldt n) 0))
          vonMangoldt :=
      (sum_filter_ne_zero s).symm
    _ <= Finset.sum (N ^ Nat.log 2 x).divisors vonMangoldt :=
      sum_le_sum_of_subset_of_nonneg hCover
        (fun _ _ _ => vonMangoldt_nonneg)
    _ = Real.log ((N ^ Nat.log 2 x : Nat) : Real) := vonMangoldt_sum
    _ = (Nat.log 2 x : Real) * Real.log N := by
      rw [Nat.cast_pow, log_pow]

end BombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis

theorem natLog_two_le_real_log_div {x : Nat} (hx : 0 < x) :
    (Nat.log 2 x : Real) <= Real.log x / Real.log (2 : Real) := by
  have hxNe : Ne x 0 := by omega
  have hPower : 2 ^ Nat.log 2 x <= x := Nat.pow_log_le_self 2 hxNe
  have hRaw : ((2 ^ Nat.log 2 x : Nat) : Real) <= (x : Real) :=
    Nat.cast_le.mpr hPower
  norm_num only [Nat.cast_pow] at hRaw
  have hLogPower : Real.log ((2 : Real) ^ Nat.log 2 x) <= Real.log x :=
    log_le_log (by positivity) hRaw
  rw [log_pow] at hLogPower
  have hLogTwo : 0 < Real.log (2 : Real) := log_pos (by norm_num)
  have hLogTwoNe : Ne (Real.log (2 : Real)) 0 := by linarith
  have hCancel :
      (Real.log x / Real.log (2 : Real)) * Real.log (2 : Real) = Real.log x := by
    field_simp [hLogTwoNe]
  nlinarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov

theorem nonCoprimeMangoldtSum_le_log_mul_log
    {N x : Nat} (hN : Ne N 0) (hx : 0 < x) :
    Finset.sum ((Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      vonMangoldt <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  calc
    Finset.sum ((Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        vonMangoldt <=
          (Nat.log 2 x : Real) * Real.log N :=
      nonCoprimeMangoldtSum_le_natLog_mul_log hN x
    _ <= (Real.log x / Real.log (2 : Real)) * Real.log N :=
      mul_le_mul_of_nonneg_right (RealAnalysis.natLog_two_le_real_log_div hx)
        (log_natCast_nonneg N)
    _ = Real.log N * Real.log x / Real.log (2 : Real) := by ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem natCast_sub_primitiveCharacter_eq {N : Nat}
    (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor) =
      if Nat.Coprime n N then 0
      else -chi.primitiveCharacter (n : ZMod chi.conductor) := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    have hInt := chi.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr h)
    have hNat :
        chi.primitiveCharacter (n : ZMod chi.conductor) = chi (n : ZMod N) := by
      simpa only [Int.cast_natCast] using hInt
    rw [hNat]
    ring
  case neg =>
    rw [if_neg h]
    have hZero : chi (n : ZMod N) = 0 :=
      chi.map_nonunit (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))
    rw [hZero]
    ring

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem norm_mangoldt_mul_natCast_sub_primitive_le
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    norm ((vonMangoldt n : Complex) *
      (chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        if Nat.Coprime n N then 0 else vonMangoldt n := by
  rw [natCast_sub_primitiveCharacter_eq]
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h, if_pos h]
    simp only [mul_zero, norm_zero, le_refl]
  case neg =>
    simp only [h, if_false]
    rw [norm_mul, norm_neg, norm_real,
      norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg
      (chi.primitiveCharacter.norm_le_one n)

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_sub_primitive_le_mangoldt
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (x : Nat) :
    norm (psiCharacterSum x N chi -
      psiCharacterSum x chi.conductor chi.primitiveCharacter) <=
        Finset.sum ((Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
          vonMangoldt := by
  classical
  unfold psiCharacterSum
  rw [<- sum_sub_distrib]
  calc
    norm (Finset.sum (Icc 1 x) (fun n =>
        (vonMangoldt n : Complex) * chi (n : ZMod N) -
          (vonMangoldt n : Complex) *
            chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        Finset.sum (Icc 1 x) (fun n => norm
          ((vonMangoldt n : Complex) * chi (n : ZMod N) -
            (vonMangoldt n : Complex) *
              chi.primitiveCharacter (n : ZMod chi.conductor))) := norm_sum_le _ _
    _ <= Finset.sum (Icc 1 x) (fun n =>
        if Nat.Coprime n N then 0 else vonMangoldt n) := by
      apply sum_le_sum
      intro n hn
      rw [<- mul_sub]
      exact DirichletCharacter.norm_mangoldt_mul_natCast_sub_primitive_le chi n
    _ = Finset.sum ((Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        vonMangoldt := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      by_cases h : Nat.Coprime n N
      case pos =>
        have hh : Not (Not (Nat.Coprime n N)) := fun hn => hn h
        rw [if_pos h, if_neg hh]
      case neg => rw [if_neg h, if_pos h]

end BombieriVinogradov.VaughanMeanValue
end

section
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_le_primitive_add_log_mul_log
    {N x : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N) (hx : 0 < x) :
    norm (psiCharacterSum x N chi) <=
      norm (psiCharacterSum x chi.conductor chi.primitiveCharacter) +
        Real.log N * Real.log x / Real.log (2 : Real) := by
  exact (norm_le_norm_add_norm_sub' (psiCharacterSum x N chi)
    (psiCharacterSum x chi.conductor chi.primitiveCharacter)).trans
    (add_le_add (le_refl _) ((norm_psiCharacterSum_sub_primitive_le_mangoldt chi x).trans
      (nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx)))

end BombieriVinogradov.VaughanMeanValue
end

section
namespace BombieriVinogradov.RealAnalysis

theorem sum_div_add_error_div_le_sum_div_add_error
    {I : Type} (s : Finset I) (f g : I -> Real) {B t : Real}
    (ht : 0 < t) (hCard : (s.card : Real) + 1 = t)
    (hfg : forall i : I, (s : Set I) i -> f i <= g i + B) :
    Finset.sum s f / t + B / t <= Finset.sum s g / t + B := by
  have hSum := sum_le_sum hfg
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hSum
  have hDiv := div_le_div_of_nonneg_right hSum ht.le
  have hCancel : t * B / t = B := by field_simp
  calc
    Finset.sum s f / t + B / t <=
        (Finset.sum s g + (s.card : Real) * B) / t + B / t :=
      add_le_add hDiv (le_refl _)
    _ = Finset.sum s g / t + ((s.card : Real) + 1) * B / t := by ring
    _ = Finset.sum s g / t + B := by rw [hCard, hCancel]

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem ofReal_psiGlobal (x : Nat) :
    (psiGlobal x : Complex) =
      Finset.sum (Icc 1 x) (fun n => (vonMangoldt n : Complex)) := by
  rw [psiGlobal, ofReal_sum]

theorem ofReal_psiProgression (x N : Nat) (a : ZMod N) :
    (psiProgression x N a : Complex) =
      Finset.sum (Icc 1 x) (fun n =>
        if a = (n : ZMod N) then (vonMangoldt n : Complex) else 0) := by
  rw [psiProgression, ofReal_sum]
  apply sum_congr rfl
  intro n _hn
  by_cases h : a = (n : ZMod N)
  case pos => simp only [if_pos h]
  case neg => simp only [if_neg h, ofReal_zero]

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem sum_characters_weighted_eq_totient_mul_residue
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum univ (fun chi : _root_.DirichletCharacter Complex N =>
      chi (Inv.inv (a : ZMod N)) *
        Finset.sum s (fun n => f n * chi (n : ZMod N))) =
      (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
  classical
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _hn
  calc
    Finset.sum univ (fun chi : _root_.DirichletCharacter Complex N =>
        chi (Inv.inv (a : ZMod N)) * (f n * chi (n : ZMod N))) =
        f n * Finset.sum univ (fun chi : _root_.DirichletCharacter Complex N =>
          chi (Inv.inv (a : ZMod N)) * chi (n : ZMod N)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro chi _hchi
      ring
    _ = f n * (if (a : ZMod N) = (n : ZMod N) then (N.totient : Complex) else 0) := by
      rw [_root_.DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex) a.isUnit]
    _ = (N.totient : Complex) *
        (if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
      by_cases h : (a : ZMod N) = (n : ZMod N)
      case pos => rw [if_pos h, if_pos h]; ring
      case neg => rw [if_neg h, if_neg h]; ring

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem totient_mul_residue_eq_nonprincipal_add_principal
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) =
      Finset.sum (univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) +
        Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) := by
  have hOne : (1 : _root_.DirichletCharacter Complex N)
      (Inv.inv (a : ZMod N)) = 1 := by
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe (Inv.inv a)
  have hSplit := sum_erase_add
    (univ : Finset (_root_.DirichletCharacter Complex N))
    (fun chi => chi (Inv.inv (a : ZMod N)) *
      Finset.sum s (fun n => f n * chi (n : ZMod N)))
    (mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [hOne, one_mul, sum_characters_weighted_eq_totient_mul_residue] at hSplit
  exact hSplit.symm

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem norm_totient_mul_residue_sub_sum_le
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    norm ((N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) -
          Finset.sum s f) <=
      Finset.sum (univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
      norm (Finset.sum s f - Finset.sum s (fun n => f n *
        (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := by
  have hRest :
      norm (Finset.sum (univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N)))) <=
      Finset.sum (univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro chi _hchi
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (chi.norm_le_one (Inv.inv (a : ZMod N)))
  calc
    norm ((N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) -
          Finset.sum s f) =
      norm (Finset.sum (univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) -
        (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)))) := by
      rw [totient_mul_residue_eq_nonprincipal_add_principal]
      congr 1
      ring
    _ <= norm (Finset.sum (univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
        norm (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := norm_sub_le _ _
    _ <= Finset.sum (univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
        norm (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) :=
      add_le_add hRest (le_refl _)

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem principal_natCast_eq_indicator (N n : Nat) :
    (1 : _root_.DirichletCharacter Complex N) (n : ZMod N) =
      if Nat.Coprime n N then 1 else 0 := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  case neg =>
    rw [if_neg h]
    exact (1 : _root_.DirichletCharacter Complex N).map_nonunit
      (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem sum_sub_principal_eq_sum_filter (N : Nat)
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum s f - Finset.sum s (fun n =>
      f n * (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) =
      Finset.sum (s.filter (fun n => Not (Nat.Coprime n N))) f := by
  rw [<- sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro n _hn
  rw [principal_natCast_eq_indicator]
  by_cases h : Nat.Coprime n N
  case pos =>
    have hNot : Not (Not (Nat.Coprime n N)) := fun hBad => hBad h
    rw [if_pos h, if_neg hNot, mul_one, sub_self]
  case neg =>
    rw [if_neg h, if_pos h, mul_zero, sub_zero]

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem norm_psiGlobal_sub_principal_le_log_mul_log
    {N x : Nat} [NeZero N] (hx : 0 < x) :
    norm ((WeightedBombieriVinogradov.psiGlobal x : Complex) -
      VaughanMeanValue.psiCharacterSum x N (1 : _root_.DirichletCharacter Complex N)) <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  rw [WeightedBombieriVinogradov.ofReal_psiGlobal, VaughanMeanValue.psiCharacterSum,
    sum_sub_principal_eq_sum_filter, <- ofReal_sum]
  rw [Complex.norm_of_nonneg
    (sum_nonneg (fun _ _ => vonMangoldt_nonneg))]
  exact nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.RealAnalysis

theorem abs_sub_div_le_of_abs_mul_sub_le {t p q B : Real}
    (ht : 0 < t) (h : abs (t * p - q) <= B) :
    abs (p - q / t) <= B / t := by
  have hId : t * (p - q / t) = t * p - q := by field_simp
  have hQuotient : t * (B / t) = B := by field_simp
  have hAbs : abs (t * p - q) = t * abs (p - q / t) := by
    rw [<- hId, abs_mul, abs_of_pos ht]
  have hScaled : t * abs (p - q / t) <= t * (B / t) := by
    rw [<- hAbs, hQuotient]
    exact h
  exact le_of_mul_le_mul_left hScaled ht

end BombieriVinogradov.RealAnalysis
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <=
      Finset.sum (univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) / (N.totient : Real) +
      Real.log N * Real.log x / ((N.totient : Real) * Real.log (2 : Real)) := by
  have hFinite := DirichletCharacter.norm_totient_mul_residue_sub_sum_le a
    (Icc 1 x) (fun n => (vonMangoldt n : Complex))
  rw [<- ofReal_psiProgression, <- ofReal_psiGlobal] at hFinite
  change norm ((N.totient : Complex) * (psiProgression x N (a : ZMod N) : Complex) -
      (psiGlobal x : Complex)) <=
    Finset.sum (univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) +
    norm ((psiGlobal x : Complex) - VaughanMeanValue.psiCharacterSum x N
      (1 : _root_.DirichletCharacter Complex N)) at hFinite
  have hBound := hFinite.trans (add_le_add (le_refl _)
    (DirichletCharacter.norm_psiGlobal_sub_principal_le_log_mul_log hx))
  rw [<- ofReal_natCast N.totient, <- ofReal_mul,
    <- ofReal_sub, norm_real, norm_eq_abs] at hBound
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hNormalized := RealAnalysis.abs_sub_div_le_of_abs_mul_sub_le hTotient hBound
  simpa only [add_div, div_div, mul_comm (Real.log (2 : Real)) (N.totient : Real)]
    using hNormalized

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le_primitive
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <=
      Finset.sum N.divisors (fun d =>
        Finset.sum ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => norm (VaughanMeanValue.psiCharacterSum x d chi))) / (N.totient : Real) +
      Real.log N * Real.log x / Real.log (2 : Real) := by
  have hCard :
      ((univ.erase (1 : _root_.DirichletCharacter Complex N)).card : Real) + 1 =
        (N.totient : Real) := by
    have hCast := congrArg (fun m : Nat => (m : Real))
      (DirichletCharacter.card_nonprincipal_add_one_eq_totient (N := N))
    simpa only [Nat.cast_add, Nat.cast_one] using hCast
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hAverage := RealAnalysis.sum_div_add_error_div_le_sum_div_add_error
    (univ.erase (1 : _root_.DirichletCharacter Complex N))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x chi.conductor chi.primitiveCharacter))
    hTotient hCard
    (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_primitive_add_log_mul_log chi hx)
  simp only [div_div, mul_comm (Real.log (2 : Real)) (N.totient : Real)] at hAverage
  have hCombined := (abs_psiProgression_sub_psiGlobal_div_totient_le a hx).trans hAverage
  rw [DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors (N := N)
    (fun d chi => norm (VaughanMeanValue.psiCharacterSum x d chi))] at hCombined
  exact hCombined

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
    {X : Real} {N y : Nat} [NeZero N] (a : Units (ZMod N))
    (hX : 2 <= X) (hy : y <= Nat.floor X) :
    abs (psiProgression y N (a : ZMod N) - psiGlobal y / (N.totient : Real)) <=
      Finset.sum N.divisors (fun d =>
        Finset.sum ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => VaughanMeanValue.maximalPsiNorm X chi)) / (N.totient : Real) +
      Real.log N * Real.log X / Real.log (2 : Real) := by
  have hX0 : 0 <= X := by linarith
  have hX1 : 1 <= X := by linarith
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  by_cases hZero : y = 0
  case pos =>
    subst y
    rw [psiProgression_zero, psiGlobal_zero, zero_div, sub_zero, abs_zero]
    exact add_nonneg (div_nonneg
      (sum_nonneg (fun d _ => sum_nonneg
        (fun chi _ => VaughanMeanValue.maximalPsiNorm_nonneg X chi))) hTotient.le)
      (RealAnalysis.log_mul_log_div_log_two_nonneg N hX1)
  case neg =>
    apply (abs_psiProgression_sub_psiGlobal_div_totient_le_primitive a
      (Nat.pos_of_ne_zero hZero)).trans
    exact add_le_add (div_le_div_of_nonneg_right
      (sum_le_sum (fun d _ => sum_le_sum
        (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_maximalPsiNorm chi hy)))
      hTotient.le) (RealAnalysis.log_mul_log_nat_le_of_le_floor hX0
        (Nat.pos_of_ne_zero hZero) hy)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem maximalWeightedDiscrepancy_le_primitive
    {X : Real} {N : Nat} [NeZero N] (hX : 2 <= X) :
    maximalWeightedDiscrepancy X N <=
      Finset.sum N.divisors (nonprincipalPrimitiveMaximalSum X) / (N.totient : Real) +
        Real.log N * Real.log X / Real.log (2 : Real) := by
  unfold maximalWeightedDiscrepancy
  exact ciSup_le (fun a => ciSup_le (fun y =>
    abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
      a hX (Nat.le_of_lt_succ y.isLt)))

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem averageWeightedDiscrepancy_le_primitiveConductorMean
    (Q : Nat) {X : Real} (hX : 2 <= X) :
    averageWeightedDiscrepancy X Q <=
      (1 + Real.log Q) ^ 2 * primitiveConductorMean X Q +
        (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by
  have hX1 : 1 <= X := by linarith
  unfold averageWeightedDiscrepancy
  calc
    Finset.sum (Icc 1 Q) (maximalWeightedDiscrepancy X) <=
        Finset.sum (Icc 1 Q) (fun q =>
          Finset.sum q.divisors (nonprincipalPrimitiveMaximalSum X) / (q.totient : Real) +
            Real.log q * Real.log X / Real.log (2 : Real)) := by
      apply sum_le_sum
      intro q hq
      have hqPos : 0 < q :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hq).1
      let : NeZero q := NeZero.mk (Nat.ne_of_gt hqPos)
      exact maximalWeightedDiscrepancy_le_primitive hX
    _ = Finset.sum (Icc 1 Q)
          (fun q => Finset.sum q.divisors (nonprincipalPrimitiveMaximalSum X) /
            (q.totient : Real)) +
        Finset.sum (Icc 1 Q)
          (fun q => Real.log q * Real.log X / Real.log (2 : Real)) :=
      sum_add_distrib
    _ <= (1 + Real.log Q) ^ 2 * primitiveConductorMean X Q +
        (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) :=
      add_le_add
        (sum_weighted_divisors_div_totient_le_log_sq Q
          (nonprincipalPrimitiveMaximalSum X) (nonprincipalPrimitiveMaximalSum_nonneg X))
        (RealAnalysis.sum_log_mul_log_div_log_two_le Q (X := X) hX1)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.PrimeCountingConversion


noncomputable def centeredPsiCoefficient (n q : Nat) (a : ZMod q) : Real :=
  (if a = (n : ZMod q) then vonMangoldt n else 0) -
    vonMangoldt n / (q.totient : Real)


end BombieriVinogradov.PrimeCountingConversion
end

section
namespace BombieriVinogradov.PrimeCountingConversion


theorem sum_centeredPsiCoefficient (N q : Nat) (a : ZMod q) :
    Finset.sum (Icc 1 N) (fun n => centeredPsiCoefficient n q a) =
      WeightedBombieriVinogradov.psiProgression N q a -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real) := by
  unfold centeredPsiCoefficient WeightedBombieriVinogradov.psiProgression
    WeightedBombieriVinogradov.psiGlobal
  rw [sum_sub_distrib, sum_div]


end BombieriVinogradov.PrimeCountingConversion
end

section
namespace BombieriVinogradov.PrimeCountingConversion


theorem abs_sum_centeredPsiCoefficient_le_maximal {X : Real} {q k : Nat}
    (a : Units (ZMod q)) (hk : k <= Nat.floor X) :
    abs (Finset.sum (Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) <=
      WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q := by
  let F : Units (ZMod q) -> Real := fun u =>
    iSup (fun y : Fin (Nat.floor X + 1) =>
      abs (WeightedBombieriVinogradov.psiProgression y.val q (u : ZMod q) -
        WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real)))
  let H : Fin (Nat.floor X + 1) -> Real := fun y =>
    abs (WeightedBombieriVinogradov.psiProgression y.val q (a : ZMod q) -
      WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real))
  let y : Fin (Nat.floor X + 1) :=
    { val := k, isLt := Nat.lt_succ_of_le hk }
  unfold WeightedBombieriVinogradov.maximalWeightedDiscrepancy
  change abs (Finset.sum (Icc 1 k)
    (fun n => centeredPsiCoefficient n q (a : ZMod q))) <= iSup F
  calc
    abs (Finset.sum (Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) = H y := by
        dsimp [H, y]
        rw [sum_centeredPsiCoefficient]
    _ <= iSup H := le_ciSup (Set.finite_range H).bddAbove y
    _ = F a := by rfl
    _ <= iSup F := le_ciSup (Set.finite_range F).bddAbove a

end BombieriVinogradov.PrimeCountingConversion
end

end
end

end T4Kit

section T5Kit
namespace OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1_H2_R1
open Finset Real Filter ArithmeticFunction
open scoped Classical
def H2 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0:ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Icc 1 k, (d:ℝ) * P x d ≤ (C * Real.log ((x:ℝ)*k)^3) *
      (x + (x:ℝ)^(5/6:ℝ)*k + (x:ℝ)^(1/2:ℝ)*(k:ℝ)^2)

end OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1_H2_R1
noncomputable section
namespace V
open MeasureTheory Real
open DirichletCharacter (IsPrimitive isPrimitive_def conductor_inv)
open scoped BigOperators Classical ComplexConjugate Convolution FourierTransform Interval
instance (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _
abbrev D := DirichletCharacter ℂ
abbrev Z := ZMod
abbrev Λ := ArithmeticFunction.vonMangoldt
abbrev μ : ArithmeticFunction ℝ := ArithmeticFunction.moebius
abbrev ζ : ArithmeticFunction ℝ := ArithmeticFunction.zeta
abbrev φ := Nat.totient
abbrev β := Nat.divisorsAntidiagonal
abbrev γ := @Nat.mem_divisorsAntidiagonal
abbrev η := @Nat.right_ne_zero_of_mem_divisorsAntidiagonal
abbrev θ := @ArithmeticFunction.mul_apply
abbrev κ := @mul_le_mul_of_nonneg_left
abbrev ν := @mul_le_mul_of_nonneg_right
abbrev σ := @mul_le_mul
abbrev τ := @mul_nonneg
abbrev ψ := @abs_of_nonneg
abbrev ω := Real.log_natCast_nonneg
abbrev Γ := @Real.log_le_log
abbrev Δ := @div_le_div_of_nonneg_right
abbrev Θ := @Finset.sum_congr
abbrev Ξ := @Finset.sum_le_sum
abbrev Φ := @Finset.sum_le_sum_of_subset_of_nonneg
abbrev Ψ := @Finset.mem_Icc
abbrev Ω := @Finset.mem_filter
abbrev υ := @Finset.mem_range
abbrev ς := @norm_sum_le
abbrev Α := @pow_le_pow_left₀
abbrev Β := Real.fourierChar
abbrev Ε := @ZMod.stdAddChar
abbrev Ζ := @ArithmeticFunction.vonMangoldt_nonneg
abbrev Η := @ArithmeticFunction.vonMangoldt_le_log
abbrev Κ := ArithmeticFunction.moebius_eq_or
abbrev Μ := @ArithmeticFunction.zeta_apply_ne
abbrev Ν := @DirichletCharacter.norm_le_one
abbrev Ο := @norm_nonneg
abbrev Ρ := @sq_nonneg
abbrev Τ := @Real.sqrt_nonneg
abbrev Υ := @Real.sqrt_le_sqrt
abbrev Χ := @Complex.normSq_eq_conj_mul_self
abbrev À := @Nat.le_div_iff_mul_le
abbrev Á := @Nat.pos_of_ne_zero
abbrev Â := @MeasureTheory.integral_indicator
abbrev Ã := @norm_mul
abbrev Ä := @Finset.mul_sum
abbrev Å := @Finset.sum_mul
abbrev Æ := @Finset.sum_nonneg
abbrev Ç := @Finset.sum_eq_zero
abbrev È := @Finset.sum_add_distrib
abbrev É := @Complex.norm_real
abbrev Ê := @Complex.ofReal_sum
abbrev Ë := @Complex.ofReal_mul
abbrev Ì := Complex.I
abbrev Í := Complex.exp
abbrev Î := @Complex.normSq_eq_norm_sq
abbrev Ï := @Complex.norm_conj
abbrev Ð := @Nat.mul_comm
abbrev Ñ := @Nat.mul_pos
abbrev Ò := @Nat.ne_of_gt
abbrev Ó := @Nat.cast_mul
abbrev Ô := @Nat.one_le_iff_ne_zero
abbrev Õ := @Nat.le_of_lt_succ
abbrev Ö := @Nat.le_mul_of_pos_right
abbrev Ø := @Nat.lt_floor_add_one
abbrev Ù := ArithmeticFunction.vonMangoldt_mul_zeta
abbrev Ú := Real.continuous_fourierChar
abbrev Û := @Circle.smul_def
abbrev Ü := @Nat.pow_log_le_self
abbrev Ý := @Real.log_nonneg
abbrev Þ := @Real.log_mul
abbrev ß := @Real.sqrt_eq_rpow
abbrev à := @Real.sq_sqrt
abbrev á := @Real.rpow_mul
abbrev â := @Finset.sum_comm
abbrev ã := @Finset.le_sup'
abbrev ä := @norm_add_le
abbrev å := @pow_nonneg
abbrev æ := @MeasureTheory.ae_of_all
abbrev ç := @Finset.sum_filter
abbrev è := @Real.log_le_sub_one_of_pos
abbrev é := @Real.mul_self_sqrt
abbrev ê := @nsmul_eq_mul
section
open Finset

lemma č
    {A : Type*} [AddCommMonoid A] (F : ℕ → ℕ → A) (y : ℕ) :
    ∑ n ∈ Icc 1 y, ∑ pr ∈ β n,
        F pr.1 pr.2 =
      ∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m), F m k := by
  classical
  rw [sum_sigma', sum_sigma']
  apply sum_bij
    (fun x _ => Sigma.mk x.2.1 x.2.2)
  · intro x hx
    rcases mem_sigma.1 hx with ⟨hn, hp⟩
    rcases γ.1 hp with ⟨a, hn0⟩
    have g : Ne x.2.1 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
    have h : Ne x.2.2 0 := η hp
    apply mem_sigma.2
    constructor
    · exact Ψ.2 ⟨Ô.2 g, by
        calc
          x.2.1 ≤ x.2.1 * x.2.2 :=
            Ö x.2.1 (Á h)
          _ = x.1 := a
          _ ≤ y := (Ψ.1 hn).2⟩
    · apply Ψ.2
      constructor
      · exact Ô.2 h
      · apply (À (Á g)).2
        simpa [Ð, a] using (Ψ.1 hn).2
  · intro x hx z hz f
    rcases x with ⟨n, ⟨m, k⟩⟩
    rcases z with ⟨n', ⟨m', k'⟩⟩
    simp only [Sigma.mk.injEq] at f
    rcases f with ⟨rfl, rfl⟩
    have e := (γ.1
      (mem_sigma.1 hx).2).1
    have d := (γ.1
      (mem_sigma.1 hz).2).1
    have i : n = n' := e.symm.trans d
    cases i
    rfl
  · intro z hz
    rcases z with ⟨m, k⟩
    rcases mem_sigma.1 hz with ⟨hm, hk⟩
    have b : 0 < m := (Ψ.1 hm).1
    have c : 0 < k := (Ψ.1 hk).1
    have a : m * k ≤ y :=
      (by
        have := (À b).1 (Ψ.1 hk).2
        simpa [Ð] using this)
    refine ⟨Sigma.mk (m * k) (m, k), ?_, ?_⟩
    · apply mem_sigma.2
      constructor
      · exact Ψ.2 ⟨Ñ b c, a⟩
      · exact γ.2 ⟨rfl,
          (Ñ b c).ne'⟩
    · rfl
  · intro x hx
    rfl

def ë (q : ℕ) : Finset (D q) := by
  classical
  exact univ.filter IsPrimitive
def ô (a : ℤ → ℂ) (M : ℤ) (N q : ℕ)
    (χ : D q) : ℂ :=
  ∑ n ∈ Ioc M (M + (N : ℤ)), a n * χ (n : Z q)
def ù {q : ℕ} (a : (Z q)ˣ → ℂ)
    (χ : D q) : ℂ := by
  letI : Fintype (Z q)ˣ := Fintype.ofFinite _
  exact ∑ x, a x * χ (x : Z q)

def ð (a b : ℕ → ℂ)
    (M N Y q : ℕ) (χ : D q) : ℂ :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
    if m * n ≤ Y then a m * b n * χ ((m * n : ℕ) : Z q) else 0
def Ė (a b : ℕ → ℂ)
    (M N X : ℕ) {q : ℕ} (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖ð a b M N Y q χ‖
def ą (a : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 M, ‖a m‖ ^ 2
def ċ (a : ℕ → ℂ) (n : ℤ) : ℂ :=
  a n.toNat
def ñ (a : ℕ → ℂ) (M q : ℕ)
    (χ : D q) : ℂ :=
  ô (ċ a) 0 M q χ
def ú (a : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ n ∈ Ioc (0 : ℤ) (M : ℤ), ‖ċ a n‖ ^ 2
def ě (a b : ℕ → ℂ) (M N q : ℕ)
    (χ : D q) : ℂ :=
  ñ a M q χ * ñ b N q χ

lemma aj {q : ℕ} [NeZero q] (x : Z q) :
    star (Ε x) = Ε (-x) := by
  have a : 0 < ringChar (Z q) := by
    rw [ZMod.ringChar_zmod_n]
    exact Á (NeZero.ne q)
  simpa only [RCLike.star_def, AddChar.inv_apply] using
    (AddChar.starComp_apply a (φ := Ε) x)
lemma ab {q : ℕ} [NeZero q] (x y : Z q) :
    (∑ a : Z q,
        star (Ε (x * a)) * Ε (y * a)) =
      if x = y then (q : ℂ) else 0 := by
  have b (a : Z q) : -(x * a) + y * a = a * (y - x) := by
    ring
  simp_rw [aj, ← AddChar.map_add_eq_mul, b]
  simpa [sub_eq_zero, eq_comm] using
    (AddChar.sum_mulShift (R := Z q) (R' := ℂ) (y - x)
      (ZMod.isPrimitive_stdAddChar q))
def Ĝ {q : ℕ} [NeZero q] (f : Z q → ℂ)
    (a : Z q) : ℂ :=
  ∑ x, f x * Ε (x * a)
lemma bd {q : ℕ} [NeZero q] (f : Z q → ℂ) :
    (∑ a : Z q, star (Ĝ f a) * Ĝ f a) =
      (q : ℂ) * ∑ x, star (f x) * f x := by
  classical
  unfold Ĝ
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [â]
  conv_lhs =>
    enter [2, x]
    rw [â]
  have b (a x y : Z q) :
      star (Ε (x * a)) * star (f x) *
          (f y * Ε (y * a)) =
        (star (f x) * f y) *
          (star (Ε (x * a)) * Ε (y * a)) := by
    ring
  simp_rw [b]
  simp_rw [← Ä]
  simp_rw [ab]
  simp [mul_ite]
  rw [← Å]
  ring

lemma ay (q : ℕ) (f : D q → ℝ)
    (hf : ∀ χ, 0 ≤ f χ) :
    ∑ χ ∈ ë q, f χ ≤ ∑ χ, f χ := by
  classical
  exact Finset.sum_le_univ_sum_of_nonneg (s := ë q) hf
lemma a1 {q : ℕ} (χ : D q)
    (x : (Z q)ˣ) :
    star (χ (x : Z q)) = χ ((x : Z q)⁻¹) := by
  rw [MulChar.star_apply']
  rw [MulChar.inv_apply_eq_inv']
  simp
lemma ū {q : ℕ} [NeZero q]
    (x y : (Z q)ˣ) :
    (∑ χ : D q,
        star (χ (x : Z q)) * χ (y : Z q)) =
      if x = y then ((φ q) : ℂ) else 0 := by
  simp_rw [a1]
  simpa only [Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
      x.isUnit (y : Z q))
lemma b7 {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    (∑ χ : D q,
        star (ù a χ) * ù a χ) =
      ((φ q) : ℂ) * ∑ x, star (a x) * a x := by
  classical
  unfold ù
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [â]
  conv_lhs =>
    enter [2, y]
    rw [â]
  have b (χ : D q) (x y : (Z q)ˣ) :
      star (χ (x : Z q)) * star (a x) *
          (a y * χ (y : Z q)) =
        (star (a x) * a y) *
          (star (χ (x : Z q)) * χ (y : Z q)) := by
    ring
  simp_rw [b]
  simp_rw [← Ä]
  simp_rw [ū]
  simp [mul_ite]
  rw [← Å]
  ring
lemma a6 {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    (∑ χ : D q, ‖ù a χ‖ ^ 2) =
      (φ q : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp_rw [← Î]
  push_cast
  simpa only [Χ, RCLike.star_def] using
    (b7 a)
lemma Ŭ {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    ∑ χ ∈ ë q, ‖ù a χ‖ ^ 2 ≤
      (φ q : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
  calc
    _ ≤ ∑ χ : D q,
        ‖ù a χ‖ ^ 2 :=
      ay q _ (fun χ => Ρ ‖ù a χ‖)
    _ = _ := a6 a

lemma ō {q : ℕ} [NeZero q]
    (χ : D q) :
    (∑ x : Z q, star (χ x) * χ x) = ((φ q) : ℂ) := by
  calc
    _ = ∑ x : Z q, (star χ * χ) x := by
      simp only [MulChar.star_apply, MulChar.mul_apply]
    _ = ∑ x : Z q, (1 : D q) x := by
      rw [MulChar.star_eq_inv]
      simp
    _ = _ := by
      rw [MulChar.sum_one_eq_card_units]
      norm_cast
      convert ZMod.card_units_eq_totient q
lemma ak {q : ℕ} [NeZero q]
    (χ : D q) :
    (∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a)) =
      (q : ℂ) * ((φ q) : ℂ) := by
  calc
    _ = ∑ a : Z q,
        star (Ĝ (fun x => χ x) a) *
          Ĝ (fun x => χ x) a := by
      simp only [Ĝ, gaussSum, AddChar.mulShift_apply, mul_comm]
    _ = (q : ℂ) * ∑ x : Z q, star (χ x) * χ x :=
      bd (fun x => χ x)
    _ = _ := by rw [ō]
lemma Ŗ {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ) :
    (∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a)) =
      ((φ q) : ℂ) *
        (star (gaussSum χ Ε) * gaussSum χ Ε) := by
  simp_rw [gaussSum_mulShift_of_isPrimitive Ε c]
  simp_rw [star_mul]
  have b (a : Z q) :
      star (gaussSum χ Ε) * star (χ⁻¹ a) *
          (χ⁻¹ a * gaussSum χ Ε) =
        (star (χ⁻¹ a) * χ⁻¹ a) *
          (star (gaussSum χ Ε) * gaussSum χ Ε) := by
    ring
  simp_rw [b]
  rw [← Å]
  rw [ō (χ := χ⁻¹)]
lemma Ō {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ) :
    star (gaussSum χ Ε) * gaussSum χ Ε =
      (q : ℂ) := by
  have b : ((φ q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  apply mul_left_cancel₀ b
  calc
    ((φ q) : ℂ) *
        (star (gaussSum χ Ε) * gaussSum χ Ε) =
      ∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a) :=
      (Ŗ c).symm
    _ = (q : ℂ) * ((φ q) : ℂ) := ak χ
    _ = ((φ q) : ℂ) * (q : ℂ) := by ring
lemma ż {q : ℕ} [NeZero q]
    {χ : D q} (a : IsPrimitive χ) :
    Complex.normSq (gaussSum χ Ε) = (q : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [Χ]
  simpa only [RCLike.star_def] using Ō a
lemma ļ {q : ℕ} [NeZero q]
    {χ : D q} (a : IsPrimitive χ) :
    ‖gaussSum χ Ε‖ ^ 2 = (q : ℝ) := by
  rw [← Î]
  exact ż a

lemma be {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (k : ι → ι → ℝ) (hk : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ k i j)
    (d : ∀ i ∈ s, ∀ j ∈ s, k i j = k j i)
    {B : ℝ} (c : ∀ i ∈ s, ∑ j ∈ s, k i j ≤ B) (b : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j ≤
      B * ∑ i ∈ s, b i ^ 2 := by
  have a (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      2 * (b i * b j * k i j) ≤ b i ^ 2 * k i j + b j ^ 2 * k i j := by
    have g : 2 * (b i * b j) ≤ b i ^ 2 + b j ^ 2 := by
      nlinarith [Ρ (b i - b j)]
    nlinarith [ν g (hk i hi j hj)]
  have e (j : ι) (hj : j ∈ s) : ∑ i ∈ s, k i j ≤ B := by
    calc
      ∑ i ∈ s, k i j = ∑ i ∈ s, k j i := by
        apply Θ rfl
        intro i hi
        exact d i hi j hj
      _ ≤ B := c j hj
  have f :
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) ≤
        2 * (B * ∑ i ∈ s, b i ^ 2) := by
    calc
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) =
          ∑ i ∈ s, ∑ j ∈ s, 2 * (b i * b j * k i j) := by
        simp_rw [Ä]
      _ ≤ ∑ i ∈ s, ∑ j ∈ s,
          (b i ^ 2 * k i j + b j ^ 2 * k i j) := by
        exact Ξ fun i hi => Ξ fun j hj =>
          a i hi j hj
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ i ∈ s, ∑ j ∈ s, b j ^ 2 * k i j) := by
        simp_rw [È, Ä]
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ j ∈ s, b j ^ 2 * ∑ i ∈ s, k i j) := by
        congr 1
        rw [â]
        simp_rw [Ä]
      _ ≤ (∑ i ∈ s, b i ^ 2 * B) + (∑ j ∈ s, b j ^ 2 * B) := by
        apply add_le_add
        · exact Ξ fun i hi =>
            κ (c i hi) (Ρ (b i))
        · exact Ξ fun j hj =>
            κ (e j hj) (Ρ (b j))
      _ = 2 * (B * ∑ i ∈ s, b i ^ 2) := by
        simp_rw [← Å]
        ring
  linarith

lemma ŵ {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ → ι → ℂ) (b : ι → ℂ) :
    (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℝ) : ℂ) =
      ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
        ∑ r ∈ sr, conj (A r i) * A r j := by
  have a (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Î, Χ]
  rw [Ê]
  simp_rw [a]
  simp_rw [map_sum, map_mul, Å, Ä]
  rw [â]
  apply Θ rfl
  intro i hi
  rw [â]
  apply Θ rfl
  intro j hj
  apply Θ rfl
  intro r hr
  ring
lemma Ŷ {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ → ι → ℂ) (b : ι → ℂ)
    (k : ι → ι → ℝ)
    (hk : ∀ i ∈ si, ∀ j ∈ si, 0 ≤ k i j)
    (c : ∀ i ∈ si, ∀ j ∈ si, k i j = k j i)
    {B : ℝ} (e : ∀ i ∈ si, ∑ j ∈ si, k i j ≤ B)
    (d : ∀ i ∈ si, ∀ j ∈ si,
      ‖∑ r ∈ sr, conj (A r i) * A r j‖ ≤ k i j) :
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 ≤
      B * ∑ i ∈ si, ‖b i‖ ^ 2 := by
  let G : ℂ := ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
    ∑ r ∈ sr, conj (A r i) * A r j
  have a := ŵ sr si A b
  change ((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℂ) = G at a
  have f : ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := by
    calc
      ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 =
          (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℂ)).re :=
        (Complex.ofReal_re _).symm
      _ = G.re := congrArg Complex.re a
  calc
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := f
    _ ≤ ‖G‖ := Complex.re_le_norm G
    _ ≤ ∑ i ∈ si, ‖∑ j ∈ si, conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact ς _ _
    _ ≤ ∑ i ∈ si, ∑ j ∈ si, ‖conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact Ξ fun i hi => ς _ _
    _ = ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ *
          ‖∑ r ∈ sr, conj (A r i) * A r j‖ := by
      apply Θ rfl
      intro i hi
      apply Θ rfl
      intro j hj
      simp only [Ã, Ï]
    _ ≤ ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ * k i j := by
      exact Ξ fun i hi => Ξ fun j hj =>
        κ (d i hi j hj)
          (τ (Ο _) (Ο _))
    _ ≤ B * ∑ i ∈ si, ‖b i‖ ^ 2 :=
      be si k hk c e (fun i => ‖b i‖)
lemma Ű {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (e : α → β) (he : Function.Injective e)
    (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ a, g (e a) ≤ ∑ b, g b := by
  have c : univ.image e ⊆ (univ : Finset β) := by
    exact fun b hb => Finset.mem_univ b
  calc
    ∑ a, g (e a) = ∑ b ∈ univ.image e, g b :=
      (sum_image he.injOn).symm
    _ ≤ ∑ b, g b :=
      Φ c (by
        intro b hb d
        exact hg b)

lemma a7 {D : ℕ} (hD : 0 < D) {z : ℚ}
    (e : z.den ≤ D) (hz : Ne z 0) :
    (1 : ℝ) / (D : ℝ) ≤ |(z : ℝ)| := by
  have b : 1 ≤ z.num.natAbs :=
    Ô.2 (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hz))
  have f : (1 : ℝ) ≤ |(z.num : ℝ)| := by
    calc
      (1 : ℝ) ≤ (z.num.natAbs : ℝ) := by exact_mod_cast b
      _ = |(z.num : ℝ)| := by simp
  have d : 0 < (D : ℝ) := by exact_mod_cast hD
  have a : 0 < (z.den : ℝ) := by exact_mod_cast z.den_pos
  have c : (1 : ℝ) / (D : ℝ) ≤ 1 / (z.den : ℝ) := by
    gcongr
  calc
    (1 : ℝ) / (D : ℝ) ≤ 1 / (z.den : ℝ) := c
    _ ≤ |(z.num : ℝ)| / (z.den : ℝ) := by gcongr
    _ = |(z : ℝ)| := by
      rw [Rat.cast_def, abs_div, abs_of_pos a]
lemma az {Q : ℕ} (hQ : 0 < Q) {x y : ℚ}
    (hx : x.den ≤ Q) (hy : y.den ≤ Q) (c : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(x : ℝ) - (y : ℝ)| := by
  let z : ℚ := x - y
  have d : Ne z 0 := sub_ne_zero.2 c
  have b : z.den ≤ x.den * y.den :=
    Nat.le_of_dvd (Ñ x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
  have a : z.den ≤ Q ^ 2 := by
    calc
      z.den ≤ x.den * y.den := b
      _ ≤ Q * Q := Nat.mul_le_mul hx hy
      _ = Q ^ 2 := by ring
  simpa [z, Nat.cast_pow] using
    a7 (D := Q ^ 2) (Nat.pow_pos hQ) a d
def ĩ (x y : ℚ) : ℝ :=
  min |(x : ℝ) - (y : ℝ)| (1 - |(x : ℝ) - (y : ℝ)|)
lemma b0 {Q : ℕ} (hQ : 0 < Q) {x y : ℚ}
    (o : 0 ≤ x) (k : x < 1) (n : 0 ≤ y) (m : y < 1)
    (e : x.den ≤ Q) (c : y.den ≤ Q) (j : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ ĩ x y := by
  have f := az hQ e c j
  have a : |x - y| < (1 : ℚ) := by
    rw [abs_lt]
    constructor <;> linarith
  let w : ℚ := 1 - |x - y|
  have d : 0 < w := sub_pos.2 a
  have i : w.den ≤ Q ^ 2 := by
    have g : (x - y).den ≤ Q ^ 2 := by
      apply Nat.le_trans
      · exact Nat.le_of_dvd (Ñ x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
      · simpa [pow_two] using Nat.mul_le_mul e c
    simpa [w] using g
  have b : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(w : ℝ)| := by
    simpa only [Nat.cast_pow] using
      a7 (D := Q ^ 2) (Nat.pow_pos hQ) i d.ne'
  have h : |(w : ℝ)| = 1 - |(x : ℝ) - (y : ℝ)| := by
    rw [abs_of_pos]
    · simp [w]
    · exact_mod_cast d
  rw [ĩ, le_min_iff]
  exact And.intro f (h ▸ b)

def ø {q : ℕ} (a : (Z q)ˣ) : ℚ :=
  (a.1.val : ℚ) / (q : ℚ)
lemma ł {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    Nat.Coprime a.1.val q := by
  rw [← ZMod.isUnit_iff_coprime]
  simpa only [ZMod.natCast_zmod_val] using a.isUnit
lemma bf {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    (ø a).den = q := by
  have b : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have c : Nat.Coprime (a.1.val : ℤ).natAbs (q : ℤ).natAbs := by
    change Nat.Coprime a.1.val q
    exact ł a
  have d : ((ø a).den : ℤ) = (q : ℤ) := by
    simpa [ø] using Rat.den_div_eq_of_coprime b c
  exact Int.ofNat_inj.1 d
lemma a8 {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    (ø a).num = (a.1.val : ℤ) := by
  have b : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have c : Nat.Coprime (a.1.val : ℤ).natAbs (q : ℤ).natAbs := by
    change Nat.Coprime a.1.val q
    exact ł a
  simpa [ø] using Rat.num_div_eq_of_coprime b c
abbrev Ā (Q : ℕ) :=
  Sigma fun q : {q : ℕ // q ∈ Icc 1 Q} => (Z q.1)ˣ
def í {Q : ℕ} (i : Ā Q) : ℚ :=
  ø i.2
lemma Ő {Q : ℕ} (i : Ā Q) :
    (í i).den = i.1.1 := by
  let _ : NeZero i.1.1 := ⟨Ò (Ψ.1 i.1.2).1⟩
  exact bf i.2
lemma ĝ {Q : ℕ} (i : Ā Q) :
    0 ≤ í i := by
  unfold í ø
  positivity
lemma Ğ {Q : ℕ} (i : Ā Q) :
    í i < 1 := by
  let _ : NeZero i.1.1 := ⟨Ò (Ψ.1 i.1.2).1⟩
  unfold í ø
  rw [div_lt_one]
  · exact_mod_cast ZMod.val_lt i.2.val
  · exact_mod_cast NeZero.pos i.1.1
lemma ī (Q : ℕ) :
    Function.Injective (í (Q := Q)) := by
  intro x y g
  have e : 0 < x.1.1 := (Ψ.1 x.1.2).1
  have f : 0 < y.1.1 := (Ψ.1 y.1.2).1
  let _ : NeZero x.1.1 := ⟨e.ne'⟩
  let _ : NeZero y.1.1 := ⟨f.ne'⟩
  have i : x.1.1 = y.1.1 := by
    calc
      x.1.1 = (í x).den := (Ő x).symm
      _ = (í y).den := congrArg Rat.den g
      _ = y.1.1 := Ő y
  cases x with
  | mk q a =>
      cases y with
      | mk r b =>
          simp only at i
          have k : q = r := Subtype.ext i
          subst r
          have h : (a.1.val : ℤ) = (b.1.val : ℤ) := by
            calc
              (a.1.val : ℤ) = (ø a).num := (a8 a).symm
              _ = (ø b).num := congrArg Rat.num g
              _ = (b.1.val : ℤ) := a8 b
          have d : a.1.val = b.1.val := Int.ofNat_inj.1 h
          have c : a.val = b.val := ZMod.val_injective q.1 d
          have j : a = b := Units.ext c
          subst b
          rfl
lemma ű {Q : ℕ} (hQ : 0 < Q)
    {x y : Ā Q} (b : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ ĩ (í x) (í y) := by
  apply b0 hQ
  · exact ĝ x
  · exact Ğ x
  · exact ĝ y
  · exact Ğ y
  · rw [Ő]
    exact (Ψ.1 x.1.2).2
  · rw [Ő]
    exact (Ψ.1 y.1.2).2
  · intro a
    exact b (ī Q a)

def ì (x : ℝ) : ℂ :=
  circleMap 0 1 (2 * π * x)
@[simp]
lemma ŷ (x : ℝ) : ‖ì x‖ = 1 := by
  simp [ì]
@[simp]
lemma bp : ì 0 = 1 := by
  simp [ì, circleMap_zero]
lemma ē (x y : ℝ) :
    ì (x + y) = ì x * ì y := by
  simpa [ì, mul_add] using
    (circleMap_zero_mul 1 1 (2 * π * x) (2 * π * y)).symm
lemma š (n : ℕ) (x : ℝ) :
    ì ((n : ℝ) * x) = ì x ^ n := by
  rw [ì, ì, circleMap_zero, circleMap_zero]
  norm_num
  rw [← Complex.exp_nat_mul]
  congr 1
  ring
@[simp]
lemma bq : ì 1 = 1 := by
  simp [ì, circleMap_zero, Complex.exp_two_pi_mul_I]
@[simp]
lemma b8 (n : ℕ) : ì (n : ℝ) = 1 := by
  calc
    ì (n : ℝ) = ì ((n : ℝ) * 1) := by simp
    _ = ì 1 ^ n := š n 1
    _ = 1 := by simp
@[simp]
lemma į (x : ℝ) :
    conj (ì x) = ì (-x) := by
  rw [ì, ì, conj_circleMap_zero]
  congr 2
  ring
def ò (N : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ range N, ì ((j : ℝ) * x)
lemma bo (N : ℕ) (x : ℝ) :
    conj (ò N x) = ò N (-x) := by
  simp [ò, į]
lemma bg (N : ℕ) (x : ℝ) :
    ò N (1 - x) = conj (ò N x) := by
  rw [ò, ò]
  simp_rw [map_sum]
  apply Θ rfl
  intro j hj
  calc
    ì ((j : ℝ) * (1 - x)) =
        ì ((j : ℝ) + (-((j : ℝ) * x))) := by
      congr 1
      ring
    _ = ì (j : ℝ) * ì (-((j : ℝ) * x)) :=
      ē _ _
    _ = 1 * conj (ì ((j : ℝ) * x)) := by
      rw [b8, į]
    _ = conj (ì ((j : ℝ) * x)) := one_mul _
@[simp]
lemma Ž (N : ℕ) (x : ℝ) :
    ‖ò N (-x)‖ = ‖ò N x‖ := by
  rw [← bo]
  exact Ï _
@[simp]
lemma al (N : ℕ) (x : ℝ) :
    ‖ò N (1 - x)‖ = ‖ò N x‖ := by
  rw [bg]
  exact Ï _
@[simp]
lemma ž (N : ℕ) (x : ℝ) :
    ‖ò N |x|‖ = ‖ò N x‖ := by
  by_cases a : 0 ≤ x
  · rw [ψ a]
  · rw [abs_of_neg (lt_of_not_ge a), Ž]
def þ (x : ℝ) : ℝ := min |x| (1 - |x|)
lemma b9 {x : ℝ} (b : Ne x 0) (a : |x| < 1) :
    0 < þ x := by
  rw [þ, lt_min_iff]
  exact And.intro (abs_pos.2 b) (sub_pos.2 a)
def ā (N : ℕ) (x : ℝ) : ℝ :=
  (2 / (N : ℝ)) * ‖ò N x‖ ^ 2
@[simp]
lemma af (N : ℕ) (x : ℝ) :
    ā N (-x) = ā N x := by
  unfold ā
  rw [Ž]
lemma b1 (N : ℕ) (x : ℝ) :
    0 ≤ ā N x := by
  unfold ā
  positivity
@[simp]
lemma br (x : ℝ) : ā 0 x = 0 := by
  simp [ā]
lemma bh (N : ℕ) (x : ℝ) :
    ‖ò N x‖ ≤ N := by
  calc
    ‖ò N x‖ ≤ ∑ j ∈ range N, ‖ì ((j : ℝ) * x)‖ :=
      ς _ _
    _ = N := by simp
lemma am (N : ℕ) (x : ℝ) :
    ā N x ≤ 2 * N := by
  by_cases a : N = 0
  · simp [a]
  have c : (0 : ℝ) < N := by exact_mod_cast Á a
  have b : ‖ò N x‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    exact Α (Ο _) (bh N x) 2
  calc
    ā N x ≤ (2 / (N : ℝ)) * (N : ℝ) ^ 2 := by
      exact κ b (by positivity)
    _ = 2 * N := by field_simp
lemma bi (N : ℕ) (x : ℝ) :
    ò N x = ∑ j ∈ range N, ì x ^ j := by
  apply Θ rfl
  intro j hj
  exact š j x
lemma au (N : ℕ) (x : ℝ) :
    ò N x * (ì x - 1) = ì x ^ N - 1 := by
  rw [bi]
  exact geom_sum_mul (ì x) N
lemma ś {x : ℝ}
    (f : 0 ≤ x) (hx : x ≤ 1 / 2) :
    4 * x ≤ ‖ì x - 1‖ := by
  have a : 0 ≤ π * x := τ pi_pos.le f
  have b : |π * x| ≤ π / 2 := by
    rw [ψ a]
    nlinarith [pi_pos]
  have c := Real.mul_abs_le_abs_sin b
  rw [ψ a] at c
  rw [ì, circleMap_zero]
  norm_num
  have d : (2 : ℂ) * π * x * Ì =
      Ì * ((2 * π * x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [d, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * π * x) / 2 = π * x by ring]
  rw [norm_eq_abs, abs_mul, ψ (by norm_num : (0 : ℝ) ≤ 2)]
  have e : 2 / π * (π * x) = 2 * x := by
    field_simp [pi_ne_zero]
  nlinarith [pi_pos]
lemma Ŧ {N : ℕ} {x : ℝ}
    (d : 0 < x) (hx : x ≤ 1 / 2) :
    ‖ò N x‖ ≤ 1 / (2 * x) := by
  have e := ś d.le hx
  have a := congrArg norm (au N x)
  rw [Ã] at a
  have b : ‖ì x ^ N - 1‖ ≤ 2 := by
    calc
      ‖ì x ^ N - 1‖ ≤
          ‖ì x ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [ŷ]
  have c : ‖ò N x‖ * ‖ì x - 1‖ ≤ 2 := by
    rw [a]
    exact b
  have g : ‖ò N x‖ * (4 * x) ≤ 2 := by
    calc
      ‖ò N x‖ * (4 * x) ≤
          ‖ò N x‖ * ‖ì x - 1‖ :=
        κ e (Ο _)
      _ ≤ 2 := c
  have f : ‖ò N x‖ * (2 * x) ≤ 1 := by
    nlinarith [Ο (ò N x)]
  exact (le_div_iff₀ (mul_pos (by norm_num) d)).2 f
lemma Ĵ {N : ℕ} {x : ℝ}
    (f : Ne x 0) (e : |x| < 1) :
    ‖ò N x‖ ≤ 1 / (2 * þ x) := by
  have d : 0 < |x| := abs_pos.2 f
  by_cases a : |x| ≤ 1 / 2
  · have b : min |x| (1 - |x|) = |x| := min_eq_left (by linarith)
    calc
      ‖ò N x‖ = ‖ò N |x|‖ := (ž N x).symm
      _ ≤ 1 / (2 * |x|) := Ŧ d a
      _ = 1 / (2 * þ x) := by rw [þ, b]
  · have a' : 1 - |x| ≤ 1 / 2 := by linarith
    have c : 0 < 1 - |x| := sub_pos.2 e
    have b : min |x| (1 - |x|) = 1 - |x| := min_eq_right (by linarith)
    calc
      ‖ò N x‖ = ‖ò N |x|‖ := (ž N x).symm
      _ = ‖ò N (1 - |x|)‖ := (al N |x|).symm
      _ ≤ 1 / (2 * (1 - |x|)) := Ŧ c a'
      _ = 1 / (2 * þ x) := by rw [þ, b]
lemma Ŝ {N : ℕ} (hN : 0 < N)
    {x : ℝ} (d : Ne x 0) (c : |x| < 1) :
    ā N x ≤ 1 / (2 * (N : ℝ) * þ x ^ 2) := by
  have a := b9 d c
  have b := Ĵ (N := N) d c
  have e : ‖ò N x‖ ^ 2 ≤ (1 / (2 * þ x)) ^ 2 :=
    Α (Ο _) b 2
  unfold ā
  calc
    2 / (N : ℝ) * ‖ò N x‖ ^ 2 ≤
        2 / (N : ℝ) * (1 / (2 * þ x)) ^ 2 := by
      exact κ e (by positivity)
    _ = 1 / (2 * (N : ℝ) * þ x ^ 2) := by
      field_simp [Ò hN, ne_of_gt a]
lemma Ţ (x y : ℚ) :
    þ ((x : ℝ) - (y : ℝ)) = ĩ x y := rfl
lemma ag {N : ℕ} (hN : 0 < N)
    {x y : ℚ} (e : 0 ≤ x) (b : x < 1)
    (d : 0 ≤ y) (c : y < 1) (h : Ne x y) :
    ā N ((x : ℝ) - (y : ℝ)) ≤
      1 / (2 * (N : ℝ) * ĩ x y ^ 2) := by
  have e' : (0 : ℝ) ≤ x := by exact_mod_cast e
  have b' : (x : ℝ) < 1 := by exact_mod_cast b
  have d' : (0 : ℝ) ≤ y := by exact_mod_cast d
  have c' : (y : ℝ) < 1 := by exact_mod_cast c
  have a : Ne (x : ℝ) (y : ℝ) := by exact_mod_cast h
  have g : Ne ((x : ℝ) - (y : ℝ)) 0 := sub_ne_zero.2 a
  have f : |(x : ℝ) - (y : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  simpa [Ţ] using
    Ŝ hN g f

def õ (Q : ℕ) : Finset (Ā Q) :=
  (Icc 1 Q).attach.sigma fun q => by
    let : Fintype (Z q.1)ˣ := Fintype.ofFinite _
    exact univ
@[simp]
lemma bj {Q : ℕ} (x : Ā Q) : x ∈ õ Q := by
  rcases x with ⟨q, a⟩; simp [õ]

lemma bk {α : Type*} [DecidableEq α] {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset α) (d f : α → ℝ)
    (hd : ∀ y ∈ S, 0 ≤ d y)
    (t : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ ≤ |d y - d z|)
    (w : ∀ y ∈ S, f y ≤ 2 * N)
    (x : ∀ y ∈ S, 0 < d y → f y ≤ 1 / (2 * N * (d y) ^ 2)) :
    ∑ y ∈ S, f y ≤ 2 * N + 3 / δ := by
  let a (y : α) : ℕ := ⌊d y / δ⌋₊
  have p : Set.InjOn a S := by
    intro y hy z hz e
    by_contra hne
    have ø := Nat.floor_le (div_nonneg (hd y hy) hδ.le)
    have ö := Ø (d y / δ)
    have ù := Nat.floor_le (div_nonneg (hd z hz) hδ.le)
    have ú := Ø (d z / δ)
    have î : |d y / δ - d z / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith [show (a y : ℝ) = (a z : ℝ) by exact_mod_cast e]
    have q : δ / δ ≤ |d y - d z| / δ := Δ (t y hy z hz hne) hδ.le
    rw [div_self hδ.ne', ← abs_of_pos hδ, ← abs_div, sub_div] at q
    linarith
  let m : ℕ := ⌊1 / ((N : ℝ) * δ)⌋₊ + 1
  let M : ℕ := (S.image a).sup id + 1
  let g (k : ℕ) : ℝ := if k < m then 2 * N else 1 / (2 * N * ((k : ℝ) * δ) ^ 2)
  have í : (0 : ℝ) < N := by exact_mod_cast hN
  have ë : ∀ y ∈ S, f y ≤ g (a y) := by
    intro y hy
    dsimp [g]
    split_ifs with o
    · exact w y hy
    · have n : 1 ≤ a y := by omega
      have v : (a y : ℝ) * δ ≤ d y := (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg (hd y hy) hδ.le))
      have c : 0 < (a y : ℝ) * δ := by positivity
      exact (x y hy (c.trans_le v)).trans (by gcongr)
  have ì : ∑ y ∈ S, f y ≤ ∑ k ∈ range (max m M), g k := by
    calc ∑ y ∈ S, f y ≤ ∑ y ∈ S, g (a y) := Ξ ë
      _ = ∑ k ∈ S.image a, g k := (sum_image fun y hy z hz h => p hy hz h).symm
      _ ≤ ∑ k ∈ range (max m M), g k := by
        refine Φ (fun k hk => υ.2 ?_) (fun k _ _ => by dsimp [g]; split_ifs <;> positivity)
        have ð : k ≤ (S.image a).sup id := le_sup (f := id) hk
        omega
  have u : ∑ k ∈ range (max m M), g k = (∑ k ∈ range m, g k) + ∑ k ∈ Ico m (max m M), g k := by
    rw [← sum_range_add_sum_Ico _ (le_max_left m M)]
  have ò : ∑ k ∈ range m, g k ≤ 2 * N + 2 / δ := by
    have e : ∑ k ∈ range m, g k = (m : ℝ) * (2 * N) := by
      calc _ = ∑ _k ∈ range m, (2 * (N : ℝ)) := Θ rfl fun k hk => by simp [g, υ.1 hk]
        _ = _ := by simp
    rw [e]
    have s : ((m - 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) * δ) := Nat.floor_le (by positivity)
    have ï' : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by dsimp [m]; push_cast; ring
    rw [ï', add_mul, one_mul]
    have : ((m - 1 : ℕ) : ℝ) * (2 * N) ≤ 2 / δ := by
      calc _ ≤ (1 / ((N : ℝ) * δ)) * (2 * N) := ν s (by positivity)
        _ = 2 / δ := by field_simp
    linarith
  have j : ∀ b, m ≤ b → ∑ k ∈ Ico m b, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 / (m : ℝ) - 1 / (b : ℝ) := by
    intro b hb; induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih => rw [sum_Ico_succ_top hb, ih]; push_cast; ring
  have ô : ∑ k ∈ Ico m (max m M), g k ≤ 1 / δ := by
    calc ∑ k ∈ Ico m (max m M), g k
        ≤ ∑ k ∈ Ico m (max m M), (1 / ((N : ℝ) * δ ^ 2)) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
          refine Ξ fun k hk => ?_
          have ó : m ≤ k := (mem_Ico.1 hk).1
          have n : 1 ≤ k := by omega
          have ñ : (1 : ℝ) ≤ k := by exact_mod_cast n
          have õ : (0 : ℝ) < k := by linarith
          dsimp [g]; rw [if_neg (by omega)]
          have r : 1 / (2 * (k : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
            rw [show 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) by field_simp; ring]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          calc 1 / (2 * (N : ℝ) * ((k : ℝ) * δ) ^ 2) = (1 / ((N : ℝ) * δ ^ 2)) * (1 / (2 * (k : ℝ) ^ 2)) := by field_simp
            _ ≤ _ := κ r (by positivity)
      _ = (1 / ((N : ℝ) * δ ^ 2)) * (1 / (m : ℝ) - 1 / ((max m M : ℕ) : ℝ)) := by
          rw [← Ä, j _ (le_max_left m M)]
      _ ≤ (1 / ((N : ℝ) * δ ^ 2)) * (1 / (m : ℝ)) :=
          κ (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ (1 / ((N : ℝ) * δ ^ 2)) * ((N : ℝ) * δ) := by
          refine κ ?_ (by positivity)
          have o : 1 / ((N : ℝ) * δ) < (m : ℝ) := by
            have := Ø (1 / ((N : ℝ) * δ)); dsimp [m]; push_cast; linarith
          have i : (0 : ℝ) < m := by positivity
          rw [div_le_iff₀ i]; have := (div_lt_iff₀ (show (0 : ℝ) < (N : ℝ) * δ by positivity)).1 o; linarith
      _ = 1 / δ := by field_simp
  linarith [show 2 / δ + 1 / δ = 3 / δ by ring]

lemma bl {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N) (x : Ā Q) :
    ∑ y ∈ õ Q, ā N ((í x : ℝ) - (í y : ℝ)) ≤
      18 * ((N : ℝ) + (Q : ℝ) ^ 2) := by
  let f (y : Ā Q) : ℝ := ā N ((í x : ℝ) - (í y : ℝ))
  let δ : ℝ := 1 / (Q : ℝ) ^ 2
  have j : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : 0 < δ := by positivity
  have a : ∀ (S : Finset (Ā Q)) (s c : ℝ), (s = 1 ∨ s = -1) →
      (∀ y ∈ S, y ≠ x ∧ þ ((í x : ℝ) - (í y : ℝ)) = s * (í y : ℝ) + c) →
      ∑ y ∈ S, f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 := by
    intro S s c hs hS
    have g := bk hN hδ S (fun y => s * (í y : ℝ) + c) f
      (fun y hy => by rw [← (hS y hy).2]; exact le_min (abs_nonneg _) (by
        have o : (0 : ℝ) ≤ í x := by exact_mod_cast ĝ x
        have n : (í x : ℝ) < 1 := by exact_mod_cast Ğ x
        have r : (0 : ℝ) ≤ í y := by exact_mod_cast ĝ y
        have q : (í y : ℝ) < 1 := by exact_mod_cast Ğ y
        rw [sub_nonneg, abs_le]; constructor <;> linarith))
      (fun y hy z hz e => by
        have i : |s * (í y : ℝ) + c - (s * (í z : ℝ) + c)| = |(í y : ℝ) - (í z : ℝ)| := by
          rcases hs with rfl | rfl
          · simp
          · rw [show (-1 : ℝ) * (í y : ℝ) + c - ((-1 : ℝ) * (í z : ℝ) + c) =
              -((í y : ℝ) - (í z : ℝ)) by ring, abs_neg]
        rw [i]
        exact (ű hQ e).trans (min_le_left _ _))
      (fun y _ => am N _)
      (fun y hy _ => by
        rw [← (hS y hy).2, Ţ]
        exact ag hN (ĝ x) (Ğ x)
          (ĝ y) (Ğ y) (fun h => (hS y hy).1 (ī Q h).symm))
    simpa [δ] using g
  let E := (õ Q).erase x
  have m := (sum_filter_add_sum_filter_not E (fun y => (í x : ℝ) < (í y : ℝ)) f).symm
  have t := (sum_filter_add_sum_filter_not (E.filter fun y => (í x : ℝ) < (í y : ℝ))
    (fun y => (í y : ℝ) - (í x : ℝ) ≤ 1 / 2) f).symm
  have p := (sum_filter_add_sum_filter_not (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ))
    (fun y => (í x : ℝ) - (í y : ℝ) ≤ 1 / 2) f).symm
  have i : ∑ y ∈ (E.filter fun y => (í x : ℝ) < (í y : ℝ)).filter
      (fun y => (í y : ℝ) - (í x : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ 1 (-(í x : ℝ)) (Or.inl rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_neg (by linarith), min_eq_left (by linarith)]; ring
  have w : ∑ y ∈ (E.filter fun y => (í x : ℝ) < (í y : ℝ)).filter
      (fun y => ¬ (í y : ℝ) - (í x : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ (-1) (1 + (í x : ℝ)) (Or.inr rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
  have v : ∑ y ∈ (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ)).filter
      (fun y => (í x : ℝ) - (í y : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ (-1) (í x : ℝ) (Or.inr rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      have d : (í x : ℝ) ≠ (í y : ℝ) := fun h => hy.1.1.1 (ī Q (by exact_mod_cast h)).symm
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.1 hy.1.2) d.symm]), min_eq_left (by linarith)]; ring
  have u : ∑ y ∈ (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ)).filter
      (fun y => ¬ (í x : ℝ) - (í y : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ 1 (1 - (í x : ℝ)) (Or.inl rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      have d : (í x : ℝ) ≠ (í y : ℝ) := fun h => hy.1.1.1 (ī Q (by exact_mod_cast h)).symm
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.1 hy.1.2) d.symm]), min_eq_right (by linarith)]; ring
  have k : f x ≤ 2 * N := by simpa [f] using am N 0
  have b := sum_erase_add (õ Q) f (bj x)
  change (∑ y ∈ E, f y) + f x = ∑ y ∈ õ Q, f y at b
  linarith [show (0 : ℝ) ≤ N by positivity, show (0 : ℝ) ≤ (Q : ℝ) ^ 2 by positivity]

def Ą {ι : Type*} (L : ℕ) (x : ι → ℝ)
    (r : Fin L × Fin L) (i : ι) : ℂ :=
  ì ((r.1 : ℕ) * x i) * ì (-((r.2 : ℕ) * x i))
lemma ba {ι : Type*} (L : ℕ) (x : ι → ℝ) (i j : ι) :
    ∑ r : Fin L × Fin L,
        conj (Ą L x r i) * Ą L x r j =
      ò L (x j - x i) * conj (ò L (x j - x i)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Ą, map_mul, į]
  simp only [neg_neg]
  have b (u v : Fin L) :
      (ì (-((u : ℕ) * x i)) * ì ((v : ℕ) * x i)) *
          (ì ((u : ℕ) * x j) * ì (-((v : ℕ) * x j))) =
        ì ((u : ℕ) * (x j - x i)) *
          ì (-((v : ℕ) * (x j - x i))) := by
    calc
      (ì (-((u : ℕ) * x i)) * ì ((v : ℕ) * x i)) *
          (ì ((u : ℕ) * x j) * ì (-((v : ℕ) * x j))) =
        ì (-((u : ℕ) * x i) + (v : ℕ) * x i) *
          ì ((u : ℕ) * x j + (-((v : ℕ) * x j))) := by
            rw [ē, ē]
      _ = ì
          ((-((u : ℕ) * x i) + (v : ℕ) * x i) +
            ((u : ℕ) * x j + (-((v : ℕ) * x j)))) :=
        (ē _ _).symm
      _ = ì
          ((u : ℕ) * (x j - x i) + (-((v : ℕ) * (x j - x i)))) := by
        congr 1
        ring
      _ = ì ((u : ℕ) * (x j - x i)) *
          ì (-((v : ℕ) * (x j - x i))) := ē _ _
  simp_rw [b]
  simp_rw [← Ä]
  rw [← Å]
  have a : (∑ u : Fin L, ì ((u : ℕ) * (x j - x i))) =
      ò L (x j - x i) := by
    rw [ò]
    exact (sum_range (fun u => ì ((u : ℝ) * (x j - x i)))).symm
  have c : (∑ v : Fin L, ì (-((v : ℕ) * (x j - x i)))) =
      conj (ò L (x j - x i)) := by
    calc
      (∑ v : Fin L, ì (-((v : ℕ) * (x j - x i)))) =
          ∑ v : Fin L, conj (ì ((v : ℕ) * (x j - x i))) := by
        apply Θ rfl
        intro v hv
        rw [į]
      _ = conj (∑ v : Fin L, ì ((v : ℕ) * (x j - x i))) := by
        rw [map_sum]
      _ = conj (ò L (x j - x i)) := by rw [a]
  rw [a, c]
lemma ah {ι : Type*} {N : ℕ} (hN : 0 < N)
    (x : ι → ℝ) (i j : ι) :
    ‖∑ r : Fin (2 * N) × Fin (2 * N),
        conj (Ą (2 * N) x r i) *
          Ą (2 * N) x r j‖ =
      (N : ℝ) * ā (2 * N) (x j - x i) := by
  rw [ba, Ã, Ï]
  unfold ā
  have a : Ne (N : ℝ) 0 := by exact_mod_cast Ò hN
  push_cast
  field_simp [a]
lemma a9 {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (b : Ā Q → ℂ) :
    ∑ r ∈ (univ : Finset (Fin (2 * N) × Fin (2 * N))),
        ‖∑ i ∈ õ Q,
          Ą (2 * N)
            (fun y => (í y : ℝ)) r i * b i‖ ^ 2 ≤
      ((N : ℝ) * 18 * ((2 * N : ℕ) + (Q : ℝ) ^ 2)) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by
  let a : Ā Q → ℝ := fun y => (í y : ℝ)
  let k : Ā Q → Ā Q → ℝ := fun i j =>
    (N : ℝ) * ā (2 * N) (a j - a i)
  apply Ŷ
    (univ : Finset (Fin (2 * N) × Fin (2 * N)))
    (õ Q) (Ą (2 * N) a) b k
  · intro i hi j hj
    dsimp [k]
    exact τ (Nat.cast_nonneg N) (b1 _ _)
  · intro i hi j hj
    dsimp [k, a]
    congr 1
    rw [show (í j : ℝ) - (í i : ℝ) =
      -((í i : ℝ) - (í j : ℝ)) by ring, af]
  · intro i hi
    have c := bl hQ
      (Ñ (by norm_num : 0 < 2) hN) i
    dsimp [k, a]
    calc
      ∑ j ∈ õ Q, (N : ℝ) *
          ā (2 * N) ((í j : ℝ) - (í i : ℝ)) =
        (N : ℝ) * ∑ j ∈ õ Q,
          ā (2 * N) ((í j : ℝ) - (í i : ℝ)) := by
            rw [Ä]
      _ = (N : ℝ) * ∑ j ∈ õ Q,
          ā (2 * N) ((í i : ℝ) - (í j : ℝ)) := by
        congr 1
        apply Θ rfl
        intro j hj
        rw [show (í j : ℝ) - (í i : ℝ) =
          -((í i : ℝ) - (í j : ℝ)) by ring, af]
      _ ≤ (N : ℝ) *
          (18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2)) := by
        gcongr
      _ = (N : ℝ) * 18 * ((2 * N : ℕ) + (Q : ℝ) ^ 2) := by ring
  · intro i hi j hj
    simpa using (ah hN a i j).le
def Č {Q : ℕ} (b : Ā Q → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ õ Q,
    ì ((n : ℝ) * (í i : ℝ)) * b i
def ė (N : ℕ) :
    Fin N × Fin N → Fin (2 * N) × Fin (2 * N) := fun p =>
  (⟨p.1.1 + p.2.1, by omega⟩, ⟨p.2.1, by omega⟩)
lemma ŝ (N : ℕ) :
    Function.Injective (ė N) := by
  intro p q b
  have a : p.2.1 = q.2.1 := congrArg (fun z => z.2.1) b
  have c : p.1.1 + p.2.1 = q.1.1 + q.2.1 :=
    congrArg (fun z => z.1.1) b
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    exact a
lemma Ų {Q N : ℕ}
    (b : Ā Q → ℂ) (p : Fin N × Fin N) :
    ∑ i ∈ õ Q,
        Ą (2 * N) (fun y => (í y : ℝ))
          (ė N p) i * b i =
      Č b p.1.1 := by
  apply Θ rfl
  intro i hi
  dsimp [Ą, ė, Č]
  congr 1
  rw [← ē]
  congr 1
  push_cast
  ring
lemma Ş {Q N : ℕ}
    (b : Ā Q → ℂ) :
    (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      ∑ r : Fin (2 * N) × Fin (2 * N),
        ‖∑ i ∈ õ Q,
          Ą (2 * N) (fun y => (í y : ℝ)) r i * b i‖ ^ 2 := by
  let g : (Fin (2 * N) × Fin (2 * N)) → ℝ := fun r =>
    ‖∑ i ∈ õ Q,
      Ą (2 * N) (fun y => (í y : ℝ)) r i * b i‖ ^ 2
  have a := ŝ N
  have c := Ű (ė N) a g
    (fun r => Ρ _)
  have d : ∑ p : Fin N × Fin N, g (ė N p) =
      (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [g, Ų]
    simp only [sum_const, card_univ, Fintype.card_fin, ê]
    rw [Ä]
  rw [← d]
  exact c
lemma bm {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (b : Ā Q → ℂ) :
    ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by
  have c := Ş (N := N) b
  have a := a9 hQ hN b
  have h : (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      (N : ℝ) *
        (18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
          ∑ i ∈ õ Q, ‖b i‖ ^ 2) := by
    exact c.trans (by simpa [mul_assoc] using a)
  have d : (0 : ℝ) < N := by exact_mod_cast hN
  have f : ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 :=
    (mul_le_mul_iff_of_pos_left d).1 h
  apply f.trans
  have g : 0 ≤ ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by positivity
  have e : 18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) := by
    push_cast
    nlinarith [Ρ (Q : ℝ)]
  exact ν e g
def Ă {Q : ℕ} (a : ℕ → ℂ) (N : ℕ)
    (i : Ā Q) : ℂ :=
  ∑ n ∈ range N,
    a n * ì ((n : ℝ) * (í i : ℝ))
lemma an {Q N : ℕ} (a : ℕ → ℂ) :
    (((∑ i ∈ õ Q, ‖Ă a N i‖ ^ 2 : ℝ) : ℝ) :
        ℂ) =
      ∑ n ∈ range N, a n *
        Č (Q := Q)
          (fun i : Ā Q => conj (Ă (Q := Q) a N i)) n := by
  have b (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Î, Χ]
  rw [Ê]
  simp_rw [b, Ă, Ä]
  rw [â]
  simp_rw [Č, Ä]
  apply Θ rfl
  intro n hn
  apply Θ rfl
  intro i hi
  ring
lemma b2 {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (a : ℕ → ℂ) :
    ∑ i ∈ õ Q, ‖Ă a N i‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  let S : Ā Q → ℂ := fun i => Ă a N i
  let E : ℝ := ∑ i ∈ õ Q, ‖S i‖ ^ 2
  let c : ℝ := ∑ n ∈ range N, ‖a n‖ ^ 2
  let b : Ā Q → ℂ := fun i => conj (S i)
  let T : ℕ → ℂ := fun n => Č b n
  let B : ℝ := 36 * ((N : ℝ) + (Q : ℝ) ^ 2)
  have e : 0 ≤ E := by dsimp [E]; positivity
  have k := an (Q := Q) (N := N) a
  change (E : ℂ) = ∑ n ∈ range N, a n * T n at k
  have h : E = ‖∑ n ∈ range N, a n * T n‖ := by
    calc
      E = ‖(E : ℂ)‖ := by simp [ψ e]
      _ = ‖∑ n ∈ range N, a n * T n‖ := congrArg norm k
  have o : E ≤ ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
    calc
      E = ‖∑ n ∈ range N, a n * T n‖ := h
      _ ≤ ∑ n ∈ range N, ‖a n * T n‖ := ς _ _
      _ = ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
        apply Θ rfl
        intro n hn
        rw [Ã]
  have r : E ^ 2 ≤ (∑ n ∈ range N, ‖a n‖ * ‖T n‖) ^ 2 :=
    Α e o 2
  have s := Finset.sum_mul_sq_le_sq_mul_sq (range N)
    (fun n => ‖a n‖) (fun n => ‖T n‖)
  have p : E ^ 2 ≤ c * ∑ n ∈ range N, ‖T n‖ ^ 2 := by
    exact r.trans (by simpa [c] using s)
  have d := bm hQ hN b
  have j : ∑ n ∈ range N, ‖T n‖ ^ 2 ≤ B * E := by
    rw [sum_range]
    simpa [T, B, b, E] using d
  have f : 0 ≤ c := by dsimp [c]; positivity
  have t : E ^ 2 ≤ c * (B * E) :=
    p.trans (κ j f)
  by_cases m : E = 0
  · change E ≤ B * c
    rw [m]
    dsimp [B, c]
    positivity
  · have g : 0 < E := lt_of_le_of_ne e (Ne.symm m)
    have q : E ≤ c * B := by
      apply (mul_le_mul_iff_of_pos_right g).1
      nlinarith [t]
    change E ≤ B * c
    nlinarith

lemma ŧ {q : ℕ} [NeZero q]
    (n : ℤ) (u : (Z q)ˣ) :
    ì ((n : ℝ) * (ø u : ℝ)) =
      Ε ((n : Z q) * (u : Z q)) := by
  rw [show (n : Z q) * (u : Z q) =
    (n * u.1.val : ℤ) by norm_num]
  rw [ZMod.stdAddChar_coe]
  rw [ì, circleMap_zero]
  unfold ø
  push_cast
  field_simp [NeZero.ne q]
lemma a2 {q : ℕ} [NeZero q]
    (χ : D q) (f : Z q → ℂ) :
    ∑ u : (Z q)ˣ, χ (u : Z q) * f u =
      ∑ x : Z q, χ x * f x := by
  classical
  let s : Finset (Z q) := univ.filter IsUnit
  have c : (∑ u : (Z q)ˣ, χ (u : Z q) * f u) =
      ∑ x ∈ s, χ x * f x := by
    apply sum_bij (s := (univ : Finset (Z q)ˣ))
      (t := s) (fun u hu => (u : Z q))
    · intro u hu
      simp [s, u.isUnit]
    · intro u hu v hv e
      exact Units.ext e
    · intro x hx
      have a : IsUnit x := by simpa [s] using hx
      exact ⟨a.unit, Finset.mem_univ _, a.unit_spec⟩
    · intro u hu
      rfl
  rw [c]
  apply sum_subset (filter_subset _ _)
  intro x g d
  have b : ¬IsUnit x := by simpa [s] using d
  rw [MulChar.map_nonunit χ b, zero_mul]
def î (a : ℤ → ℂ) (M : ℤ) (N q : ℕ)
    [NeZero q] (u : (Z q)ˣ) : ℂ :=
  ∑ n ∈ Ioc M (M + (N : ℤ)),
    a n * Ε ((n : Z q) * (u : Z q))
lemma ĵ {q : ℕ} [NeZero q]
    {χ : D q} (d : IsPrimitive χ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    gaussSum χ⁻¹ Ε * ô a M N q χ =
      ù (î a M N q) χ⁻¹ := by
  classical
  have b : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact d
  have c (n : ℤ) :
      ∑ u : (Z q)ˣ,
          χ⁻¹ (u : Z q) *
            Ε ((n : Z q) * (u : Z q)) =
        χ (n : Z q) * gaussSum χ⁻¹ Ε := by
    calc
      _ = ∑ x : Z q,
          χ⁻¹ x * Ε ((n : Z q) * x) :=
        a2 χ⁻¹ _
      _ = gaussSum χ⁻¹ (Ε.mulShift (n : Z q)) := by
        simp only [gaussSum, AddChar.mulShift_apply]
      _ = _ := by
        simpa using
          (gaussSum_mulShift_of_isPrimitive Ε b (n : Z q))
  unfold ô ù î
  rw [Ä]
  simp_rw [Å]
  rw [â]
  apply Θ rfl
  intro n hn
  calc
    gaussSum χ⁻¹ Ε * (a n * χ (n : Z q)) =
        a n * (χ (n : Z q) * gaussSum χ⁻¹ Ε) := by ring
    _ = a n * ∑ u : (Z q)ˣ,
        χ⁻¹ (u : Z q) * Ε ((n : Z q) * (u : Z q)) := by
      rw [c n]
    _ = ∑ u : (Z q)ˣ,
        a n * (χ⁻¹ (u : Z q) *
          Ε ((n : Z q) * (u : Z q))) := by
      rw [Ä]
    _ = ∑ u : (Z q)ˣ,
        a n * Ε ((n : Z q) * (u : Z q)) *
          χ⁻¹ (u : Z q) := by
      apply Θ rfl
      intro u hu
      ring
lemma ŗ {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (q : ℝ) * ‖ô a M N q χ‖ ^ 2 =
      ‖ù (î a M N q) χ⁻¹‖ ^ 2 := by
  have b : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact c
  calc
    (q : ℝ) * ‖ô a M N q χ‖ ^ 2 =
        ‖gaussSum χ⁻¹ Ε‖ ^ 2 *
          ‖ô a M N q χ‖ ^ 2 := by
      rw [ļ b]
    _ = ‖gaussSum χ⁻¹ Ε * ô a M N q χ‖ ^ 2 := by
      rw [Ã]
      ring
    _ = _ := by
      rw [ĵ c a M N]
lemma bb (q : ℕ) (f : D q → ℝ) :
    ∑ χ ∈ ë q, f χ⁻¹ =
      ∑ χ ∈ ë q, f χ := by
  classical
  apply sum_bij (s := ë q) (t := ë q)
    (fun χ hchi => χ⁻¹)
  · intro χ hchi
    have a : IsPrimitive χ := by
      simpa [ë] using hchi
    have b : IsPrimitive χ⁻¹ := by
      rw [isPrimitive_def, conductor_inv]
      exact a
    simpa [ë] using b
  · intro χ hchi c d heq
    simpa only [inv_inv] using congrArg Inv.inv heq
  · intro c d
    refine ⟨c⁻¹, ?_, ?_⟩
    · have a : IsPrimitive c := by
        simpa [ë] using d
      have b : IsPrimitive c⁻¹ := by
        rw [isPrimitive_def, conductor_inv]
        exact a
      simpa [ë] using b
    · simp
  · intro χ hchi
    rfl
lemma ĺ {q : ℕ} [NeZero q]
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ((q : ℝ) / (φ q : ℝ)) *
        ∑ χ ∈ ë q,
          ‖ô a M N q χ‖ ^ 2 ≤
      ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2 := by
  classical
  let b : (Z q)ˣ → ℂ := î a M N q
  let S : ℝ := ∑ χ ∈ ë q,
    ‖ô a M N q χ‖ ^ 2
  let E : ℝ := ∑ u : (Z q)ˣ, ‖b u‖ ^ 2
  have e : (q : ℝ) * S =
      ∑ χ ∈ ë q, ‖ù b χ⁻¹‖ ^ 2 := by
    dsimp [S]
    rw [Ä]
    apply Θ rfl
    intro χ hchi
    have c : IsPrimitive χ := by
      simpa [ë] using hchi
    exact ŗ c a M N
  have h :
      (∑ χ ∈ ë q, ‖ù b χ⁻¹‖ ^ 2) =
        ∑ χ ∈ ë q, ‖ù b χ‖ ^ 2 := by
    exact bb q (fun χ => ‖ù b χ‖ ^ 2)
  have d :
      ∑ χ ∈ ë q, ‖ù b χ‖ ^ 2 ≤
        (φ q : ℝ) * E := by
    simpa [E] using Ŭ b
  have f : (q : ℝ) * S ≤ (φ q : ℝ) * E := by
    rw [e, h]
    exact d
  have g : 0 < (φ q : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  change ((q : ℝ) / (φ q : ℝ)) * S ≤ E
  calc
    ((q : ℝ) / (φ q : ℝ)) * S =
        ((q : ℝ) * S) / (φ q : ℝ) := by ring
    _ ≤ ((φ q : ℝ) * E) / (φ q : ℝ) := by
      exact (div_le_div_iff_of_pos_right g).2 f
    _ = E := by field_simp
lemma Ŏ {R : Type*} [AddCommMonoid R]
    (f : ℤ → R) (M : ℤ) (N : ℕ) :
    ∑ n ∈ Ioc M (M + (N : ℤ)), f n =
      ∑ k ∈ range N, f (M + (k : ℤ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have a : M ≤ M + (N : ℤ) := by omega
      rw [Nat.cast_succ]
      rw [← add_assoc]
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one a]
      rw [sum_insert]
      · rw [Finset.sum_range_succ, ih]
        simp [add_comm, add_assoc]
      · simp
def ÿ (a : ℤ → ℂ) (M : ℤ) (k : ℕ) : ℂ :=
  a (M + (k : ℤ) + 1)
lemma Ī
    {Q q : ℕ} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    î a M N q u =
      ì (((M + 1 : ℤ) : ℝ) * (ø u : ℝ)) *
        Ă (ÿ a M) N ⟨⟨q, hq⟩, u⟩ := by
  rw [î, Ŏ]
  unfold Ă ÿ í
  rw [Ä]
  apply Θ rfl
  intro k hk
  rw [← ŧ (M + (k : ℤ) + 1) u]
  rw [show (((M + (k : ℤ) + 1 : ℤ) : ℝ) * (ø u : ℝ)) =
      (((M + 1 : ℤ) : ℝ) * (ø u : ℝ)) +
        ((k : ℝ) * (ø u : ℝ)) by
    push_cast
    ring]
  rw [ē]
  ring
lemma Ē
    {Q q : ℕ} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    ‖î a M N q u‖ =
      ‖Ă (ÿ a M) N ⟨⟨q, hq⟩, u⟩‖ := by
  rw [Ī hq a M N u]
  rw [Ã, ŷ, one_mul]
lemma Ũ {Q : ℕ} (f : Ā Q → ℝ) :
    ∑ i ∈ õ Q, f i =
      ∑ q ∈ (Icc 1 Q).attach, ∑ u : (Z q.1)ˣ, f ⟨q, u⟩ := by
  unfold õ
  rw [sum_sigma]
def đ (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2
lemma ŏ {q : ℕ} [NeZero q]
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    đ a M N q =
      ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2 := by
  simp [đ, NeZero.ne q]
lemma Ļ
    (Q : ℕ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, đ a M N q =
      ∑ i ∈ õ Q,
        ‖Ă (ÿ a M) N i‖ ^ 2 := by
  rw [Ũ]
  rw [← Finset.sum_attach (Icc 1 Q) (đ a M N)]
  apply Θ rfl
  intro q b
  let _ : NeZero q.1 := ⟨Ò (Ψ.1 q.2).1⟩
  rw [ŏ]
  apply Θ rfl
  intro u hu
  rw [Ē q.2 a M N u]
lemma ai (M : ℤ) (N Q : ℕ) (a : ℤ → ℂ)
    (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q : ℝ)) *
        ∑ χ ∈ ë q,
          ‖ô a M N q χ‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
  by_cases b : N = 0
  · subst N
    simp [ô]
  have e : 0 < N := Á b
  have d : 0 < Q := Nat.zero_lt_of_lt hQ
  have c :
      (∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q : ℝ)) *
          ∑ χ ∈ ë q,
            ‖ô a M N q χ‖ ^ 2) ≤
        ∑ q ∈ Icc 1 Q, đ a M N q := by
    apply Ξ
    intro q hq
    let _ : NeZero q := ⟨Ò (Ψ.1 hq).1⟩
    rw [ŏ]
    exact ĺ a M N
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, đ a M N q := c
    _ = ∑ i ∈ õ Q,
        ‖Ă (ÿ a M) N i‖ ^ 2 :=
      Ļ Q a M N
    _ ≤ 36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ k ∈ range N, ‖ÿ a M k‖ ^ 2 :=
      b2 d e (ÿ a M)
    _ = 36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
      rw [Ŏ (fun n => ‖a n‖ ^ 2) M N]
      rfl

lemma ų (M N Q : ℕ) (a b : ℕ → ℂ) (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        ‖ě a b M N q χ‖ ≤
      √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
        √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N) := by
  let S := (Icc 1 Q).sigma ë
  let w (i : Σ q : ℕ, D q) : ℝ := √((i.1 : ℝ) / (φ i.1))
  have d : ∀ (L : ℕ) (c : ℕ → ℂ),
      ∑ i ∈ S, (w i * ‖ñ c L i.1 i.2‖) ^ 2 ≤
        36 * ((L : ℝ) + (Q : ℝ) ^ 2) * ú c L := fun L c => by
    have f : ∑ i ∈ S, (w i * ‖ñ c L i.1 i.2‖) ^ 2 =
        ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖ñ c L q χ‖ ^ 2 := by
      rw [sum_sigma]; refine Θ rfl fun q _ => ?_
      rw [Ä]; refine Θ rfl fun χ _ => ?_
      dsimp [w]; rw [mul_pow, à (by positivity)]
    rw [f]; simpa [ñ, ú] using
      ai 0 L Q (ċ c) hQ
  have g : ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      ‖ě a b M N q χ‖ =
      ∑ i ∈ S, (w i * ‖ñ a M i.1 i.2‖) * (w i * ‖ñ b N i.1 i.2‖) := by
    rw [sum_sigma]; refine Θ rfl fun q _ => ?_
    rw [Ä]; refine Θ rfl fun χ _ => ?_
    change ((q : ℝ) / (φ q)) * ‖ñ a M q χ * ñ b N q χ‖ = _
    rw [Ã]; dsimp [w]
    have e : √((q : ℝ) / (φ q)) * √((q : ℝ) / (φ q)) = (q : ℝ) / (φ q) := é (by positivity)
    calc ((q : ℝ) / (φ q)) * (‖ñ a M q χ‖ * ‖ñ b N q χ‖)
        = (√((q : ℝ) / (φ q)) * √((q : ℝ) / (φ q))) * (‖ñ a M q χ‖ * ‖ñ b N q χ‖) := by rw [e]
      _ = _ := by ring
  rw [g]
  exact (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans (σ (Υ (d M a)) (Υ (d N b)) (Τ _) (Τ _))
end
section
open Set
def ï (a b : ℝ) : ℝ → ℂ :=
  (Icc a b).indicator fun _ => 1
lemma Ģ (a b : ℝ) : Integrable (ï a b) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma av (a b : ℝ) (c : a ≤ b) :
    ∫ x : ℝ, ï a b x = (b - a : ℂ) := by
  rw [ï, Â measurableSet_Icc]
  simp [c]
lemma ņ (a b ξ : ℝ) (c : a ≤ b) :
    𝓕 (ï a b) ξ =
      ∫ x in a..b, Í ((-2 * π * Ì * (ξ : ℂ)) * x) := by
  rw [Real.fourier_eq]
  simp only [ï, Û, Real.fourierChar_apply]
  rw [intervalIntegral.integral_of_le c, ← integral_Icc_eq_integral_Ioc,
    ← Â measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases d : x ∈ Icc a b
  · simp only [indicator_of_mem d, smul_eq_mul, mul_one]
    congr 1
    push_cast
    simp
    ring
  · simp [d]
lemma a3 (a b ξ : ℝ) (c : a ≤ b) (d : Ne ξ 0) :
    𝓕 (ï a b) ξ =
      (Í ((-2 * π * Ì * (ξ : ℂ)) * b) -
          Í ((-2 * π * Ì * (ξ : ℂ)) * a)) /
        (-2 * π * Ì * (ξ : ℂ)) := by
  rw [ņ a b ξ c]
  have e : Ne (-2 * π * Ì * (ξ : ℂ)) 0 := by
    norm_num [d, pi_ne_zero]
  simpa using
    (integral_exp_mul_complex (a := a) (b := b) e)
lemma ę (a b ξ : ℝ) (e : a ≤ b)
    (f : Ne ξ 0) :
    ‖𝓕 (ï a b) ξ‖ ≤ 1 / (π * |ξ|) := by
  rw [a3 a b ξ e f, norm_div]
  have c :
      ‖Í ((-2 * π * Ì * (ξ : ℂ)) * b) -
          Í ((-2 * π * Ì * (ξ : ℂ)) * a)‖ ≤ 2 := by
    calc
      _ ≤ ‖Í ((-2 * π * Ì * (ξ : ℂ)) * b)‖ +
          ‖Í ((-2 * π * Ì * (ξ : ℂ)) * a)‖ :=
        norm_sub_le _ _
      _ = 2 := by
        simp [Complex.norm_exp]
        norm_num
  have d :
      ‖-2 * π * Ì * (ξ : ℂ)‖ = 2 * π * |ξ| := by
    simp [ψ pi_pos.le, norm_eq_abs]
  rw [d]
  calc
    _ ≤ 2 / (2 * π * |ξ|) :=
      Δ c (by positivity)
    _ = 1 / (π * |ξ|) := by
      field_simp
lemma Ĕ (a b ξ : ℝ) (c : a ≤ b) :
    ‖𝓕 (ï a b) ξ‖ ≤ b - a := by
  calc
    ‖𝓕 (ï a b) ξ‖ ≤ ∫ x : ℝ, ‖ï a b x‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm
        Β volume (innerₗ ℝ) (ï a b) ξ
    _ = b - a := by
      simp only [ï, norm_indicator_eq_indicator_norm, norm_one]
      rw [Â measurableSet_Icc]
      simp [c]

def ă (ε L : ℝ) : ℝ → ℂ :=
  (ε : ℂ)⁻¹ •
    (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
      ï (-2 * ε) (L + ε))
lemma Ŕ (ε L : ℝ) : Integrable (ă ε L) := by
  have h := (Ģ 0 ε).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ)
    (Ģ (-2 * ε) (L + ε))
  change Integrable (fun x : ℝ => (ε : ℂ)⁻¹ *
    (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
      ï (-2 * ε) (L + ε)) x)
  exact h.const_mul ((ε : ℂ)⁻¹)
lemma Ń (ε L ξ : ℝ) :
    𝓕 (ă ε L) ξ =
      (ε : ℂ)⁻¹ * 𝓕 (ï 0 ε) ξ *
        𝓕 (ï (-2 * ε) (L + ε)) ξ := by
  rw [ă]
  change VectorFourier.fourierIntegral Β volume (innerₗ ℝ)
      ((ε : ℂ)⁻¹ •
        (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
          ï (-2 * ε) (L + ε))) ξ = _
  rw [VectorFourier.fourierIntegral_const_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  have a := Real.fourier_mul_convolution_eq
    (Ģ 0 ε)
    (Ģ (-2 * ε) (L + ε)) ξ
  change VectorFourier.fourierIntegral Β volume (innerₗ ℝ)
      (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
        ï (-2 * ε) (L + ε)) ξ = _ at a
  rw [a]
  ring
lemma ő (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) :
    ‖𝓕 (ă ε L) ξ‖ ≤ L + 3 * ε := by
  have b : -2 * ε ≤ L + ε := by linarith
  have e : ‖𝓕 (ï 0 ε) ξ‖ ≤ ε := by
    simpa using Ĕ 0 ε ξ a.le
  have d : ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤ L + 3 * ε := by
    convert Ĕ (-2 * ε) (L + ε) ξ b using 1
    ring
  have c : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, c]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * ε * (L + 3 * ε) := by gcongr
    _ = L + 3 * ε := by field_simp [a.ne']
lemma ş (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) (f : Ne ξ 0) :
    ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (π * |ξ|) := by
  have b : -2 * ε ≤ L + ε := by linarith
  have e : ‖𝓕 (ï 0 ε) ξ‖ ≤ ε := by
    simpa using Ĕ 0 ε ξ a.le
  have d := ę
    (-2 * ε) (L + ε) ξ b f
  have c : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, c]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * ε * (1 / (π * |ξ|)) := by gcongr
    _ = 1 / (π * |ξ|) := by field_simp [a.ne']
lemma Œ (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) (b : Ne ξ 0) :
    ‖𝓕 (ă ε L) ξ‖ ≤
      1 / (ε * π ^ 2 * |ξ| ^ 2) := by
  have c : -2 * ε ≤ L + ε := by linarith
  have f := ę 0 ε ξ a.le b
  have e := ę
    (-2 * ε) (L + ε) ξ c b
  have d : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, d]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * (1 / (π * |ξ|)) *
        (1 / (π * |ξ|)) := by gcongr
    _ = 1 / (ε * π ^ 2 * |ξ| ^ 2) := by
      field_simp [a.ne', pi_ne_zero, abs_ne_zero.2 b]
def Ď (A : ℝ) : ℝ → ℝ :=
  (Icc 0 A⁻¹).indicator fun _ => A
def ď (A ε : ℝ) : ℝ → ℝ :=
  (Ioc A⁻¹ ε⁻¹).indicator fun x => x⁻¹
def Ę (ε : ℝ) : ℝ → ℝ :=
  (Ioi ε⁻¹).indicator fun x => ε⁻¹ * x ^ (-2 : ℝ)
def ü (A ε : ℝ) : ℝ → ℝ :=
  Ď A + ď A ε + Ę ε
def Ĉ (A ε : ℝ) (x : ℝ) : ℝ :=
  ü A ε |x|
lemma Ŋ (A : ℝ) : Integrable (Ď A) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma ŋ (A ε : ℝ) (hA : 0 < A) :
    Integrable (ď A ε) := by
  have a : ContinuousOn (fun x : ℝ => x⁻¹) (Icc A⁻¹ ε⁻¹) :=
    continuousOn_inv₀.mono fun x hx => ne_of_gt ((inv_pos.2 hA).trans_le hx.1)
  exact IntegrableOn.integrable_indicator
    (a.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
lemma ŕ (ε : ℝ) (c : 0 < ε) :
    Integrable (Ę ε) := by
  have b := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num)
    (inv_pos.2 c)
  exact IntegrableOn.integrable_indicator (b.const_mul ε⁻¹) measurableSet_Ioi
lemma œ (A ε : ℝ)
    (hA : 0 < A) (a : 0 < ε) :
    Integrable (ü A ε) := by
  exact ((Ŋ A).add (ŋ A ε hA)).add
    (ŕ ε a)
lemma ac (A : ℝ) (hA : 0 < A) :
    ∫ x : ℝ, Ď A x = 1 := by
  rw [Ď, Â measurableSet_Icc]
  simp only [integral_const, Measure.real, smul_eq_mul]
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp only [sub_zero, ENNReal.toReal_ofReal (inv_nonneg.2 hA.le)]
  field_simp [hA.ne']
lemma ad (A ε : ℝ) (hA : 0 < A)
    (a : 0 < ε) (c : ε ≤ A) :
    ∫ x : ℝ, ď A ε x = log (A / ε) := by
  have b : A⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ hA a).2 c
  rw [ď, Â measurableSet_Ioc]
  rw [← intervalIntegral.integral_of_le b]
  rw [integral_inv_of_pos (inv_pos.2 hA) (inv_pos.2 a)]
  congr 1
  field_simp [hA.ne', a.ne']
lemma ao (ε : ℝ) (b : 0 < ε) :
    ∫ x : ℝ, Ę ε x = 1 := by
  rw [Ę, Â measurableSet_Ioi]
  rw [integral_const_mul]
  rw [integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (inv_pos.2 b)]
  norm_num [Real.rpow_neg_one, b.ne']
lemma Ř (A ε : ℝ) (hA : 0 < A)
    (a : 0 < ε) (b : ε ≤ A) :
    ∫ x : ℝ, ü A ε x = 2 + log (A / ε) := by
  have d := Ŋ A
  have c := ŋ A ε hA
  have e := ŕ ε a
  change ∫ x : ℝ, (Ď A x + ď A ε x) +
    Ę ε x = _
  calc
    _ = (∫ x : ℝ, Ď A x + ď A ε x) +
        ∫ x : ℝ, Ę ε x := integral_add (d.add c) e
    _ = ((∫ x : ℝ, Ď A x) +
          ∫ x : ℝ, ď A ε x) +
        ∫ x : ℝ, Ę ε x := by rw [integral_add d c]
    _ = 2 + log (A / ε) := by
      rw [ac A hA,
        ad A ε hA a b,
        ao ε a]
      ring
lemma Ĺ (A ε x : ℝ)
    (hA : 0 < A) (g : 0 < ε) (hx : x < 0) :
    ü A ε x = 0 := by
  have f : 0 < A⁻¹ := inv_pos.2 hA
  have e : 0 < ε⁻¹ := inv_pos.2 g
  have b : x ∉ Icc (0 : ℝ) A⁻¹ := fun a =>
    (not_le_of_gt hx) a.1
  have c : x ∉ Ioc A⁻¹ ε⁻¹ := fun a =>
    (not_lt_of_ge f.le) (a.1.trans hx)
  have d : x ∉ Ioi ε⁻¹ := fun a =>
    (not_lt_of_ge e.le) (a.trans hx)
  simp [ü, Ď, ď,
    Ę, b, c, d]
lemma Ľ (A ε : ℝ) (hA : 0 < A)
    (d : 0 < ε) : Integrable (Ĉ A ε) := by
  have b := œ A ε hA d
  have a : IntegrableOn (Ĉ A ε) (Ioi (0 : ℝ)) := by
    refine b.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro x hx
    rw [Ĉ, abs_of_pos (mem_Ioi.1 hx)]
  change IntegrableOn (fun x : ℝ => ü A ε |x|)
    (Ioi (0 : ℝ)) at a
  have c : IntegrableOn (Ĉ A ε) (Iic (0 : ℝ)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simpa only [Function.comp_def, Ĉ, abs_neg, neg_preimage,
      neg_Iic, neg_zero] using
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi a)
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact c.union a
lemma a4 (A ε : ℝ) (hA : 0 < A)
    (b : 0 < ε) (c : ε ≤ A) :
    ∫ x : ℝ, Ĉ A ε x =
      4 + 2 * log (A / ε) := by
  change ∫ x : ℝ, ü A ε |x| = _
  rw [integral_comp_abs]
  have a :
      ∫ x : ℝ in Ioi 0, ü A ε x =
        ∫ x : ℝ, ü A ε x := by
    rw [← Â measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hxzero
    by_cases d : x ∈ Ioi (0 : ℝ)
    · simp [d]
    · simp only [Set.indicator_apply, if_neg d]
      exact (Ĺ A ε x hA b
        (lt_of_le_of_ne (not_lt.1 d) hxzero)).symm
  rw [a, Ř A ε hA b c]
  ring
lemma ae {A ε : ℝ} (hA : 0 ≤ A) (a : 0 ≤ ε) (ξ : ℝ) :
    0 ≤ Ĉ A ε ξ := by
  unfold Ĉ ü Ď ď Ę
  have c : 0 ≤ (Icc (0 : ℝ) A⁻¹).indicator (fun _ => A) |ξ| := indicator_nonneg (fun _ _ => hA) _
  have d : 0 ≤ (Ioc A⁻¹ ε⁻¹).indicator (fun x => x⁻¹) |ξ| := indicator_nonneg (fun x hx => inv_nonneg.2 ((inv_nonneg.2 hA).trans hx.1.le)) _
  have b : 0 ≤ (Ioi ε⁻¹).indicator (fun x => ε⁻¹ * x ^ (-2 : ℝ)) |ξ| := indicator_nonneg (fun x hx => τ (inv_nonneg.2 a) (rpow_nonneg ((inv_nonneg.2 a).trans hx.le) _)) _
  simp only [Pi.add_apply]; linarith

lemma ĕ {A ε L : ℝ} (a : 0 < ε) (hL : 0 ≤ L)
    (p : L + 3 * ε ≤ A) (ξ : ℝ) :
    ‖𝓕 (ă ε L) ξ‖ ≤ Ĉ A ε ξ := by
  have n : 0 < A := by linarith
  have j : ε ≤ A := by linarith
  have m : A⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ n a).2 j
  unfold Ĉ ü Ď ď Ę
  by_cases c : |ξ| ≤ A⁻¹
  · have b : |ξ| ∈ Icc (0 : ℝ) A⁻¹ := ⟨abs_nonneg ξ, c⟩
    have e : |ξ| ∉ Ioc A⁻¹ ε⁻¹ := fun h => not_lt_of_ge c h.1
    have d : |ξ| ∉ Ioi ε⁻¹ := fun h => not_lt_of_ge (c.trans m) h
    simp only [Pi.add_apply, indicator_of_mem b, indicator_of_notMem e, indicator_of_notMem d, add_zero]
    exact (ő ε L ξ a hL).trans p
  · push Not at c
    have f : ξ ≠ 0 := abs_pos.1 ((inv_pos.2 n).trans c)
    by_cases i : |ξ| ≤ ε⁻¹
    · have g : |ξ| ∉ Icc (0 : ℝ) A⁻¹ := fun h => not_lt_of_ge h.2 c
      have b : |ξ| ∈ Ioc A⁻¹ ε⁻¹ := ⟨c, i⟩
      have d : |ξ| ∉ Ioi ε⁻¹ := fun h => not_lt_of_ge i h
      simp only [Pi.add_apply, indicator_of_notMem g, indicator_of_mem b, indicator_of_notMem d, zero_add, add_zero]
      have o : (1 : ℝ) ≤ π := by linarith [pi_gt_three]
      calc ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (π * |ξ|) := ş ε L ξ a hL f
        _ ≤ 1 / (1 * |ξ|) := one_div_le_one_div_of_le (by positivity) (ν o (abs_nonneg ξ))
        _ = |ξ|⁻¹ := by simp
    · push Not at i
      have g : |ξ| ∉ Icc (0 : ℝ) A⁻¹ := fun h => not_lt_of_ge h.2 c
      have e : |ξ| ∉ Ioc A⁻¹ ε⁻¹ := fun h => not_lt_of_ge h.2 i
      have b : |ξ| ∈ Ioi ε⁻¹ := i
      simp only [Pi.add_apply, indicator_of_notMem g, indicator_of_notMem e, indicator_of_mem b, zero_add]
      have k : (1 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
      calc ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (ε * π ^ 2 * |ξ| ^ 2) := Œ ε L ξ a hL f
        _ ≤ 1 / (ε * 1 * |ξ| ^ 2) := one_div_le_one_div_of_le (by positivity)
            (ν (κ k a.le) (Ρ _))
        _ = ε⁻¹ * |ξ| ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (abs_nonneg ξ), rpow_natCast]
            field_simp [a.ne', abs_ne_zero.2 f]

lemma Į (ε L : ℝ) (a : 0 < ε) (hL : 0 ≤ L) :
    Integrable (𝓕 (ă ε L)) :=
  (Ľ (L + 3 * ε) ε (by linarith) a).mono'
    (VectorFourier.fourierIntegral_continuous Ú (innerSL ℝ).continuous₂
      (Ŕ ε L)).aestronglyMeasurable
    (æ volume fun ξ => ĕ a hL le_rfl ξ)

lemma ů (ε L x : ℝ) (a : 0 < ε) (e : -ε ≤ x) (f : x ≤ L + ε) :
    ă ε L x = 1 := by
  have c : (fun t : ℝ => ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = ï 0 ε := by
    funext t; by_cases b : t ∈ Icc (0 : ℝ) ε
    · have d : x - t ∈ Icc (-2 * ε) (L + ε) := ⟨by linarith [b.2], by linarith [b.1]⟩
      simp only [ï, Set.indicator_apply, if_pos b, if_pos d, one_mul]
    · simp only [ï, Set.indicator_apply, if_neg b, zero_mul]
  change (ε : ℂ)⁻¹ * (∫ t : ℝ, ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 1
  rw [c, av 0 ε a.le]; norm_num [a.ne']

lemma Ň (ε L x : ℝ) (hx : L + 2 * ε < x) :
    ă ε L x = 0 := by
  have c : (fun t : ℝ => ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 0 := by
    funext t; by_cases a : t ∈ Icc (0 : ℝ) ε
    · have b : x - t ∉ Icc (-2 * ε) (L + ε) := fun h => by linarith [a.2, h.2]
      simp only [ï, Set.indicator_apply, if_pos a, if_neg b, mul_zero]; rfl
    · simp only [ï, Set.indicator_apply, if_neg a, zero_mul]; rfl
  change (ε : ℂ)⁻¹ * (∫ t : ℝ, ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 0
  rw [c]; simp

lemma Ķ (ε L x : ℝ) (b : 0 < ε) (hL : 0 ≤ L)
    (a : ContinuousAt (ă ε L) x) :
    ă ε L x = ∫ ξ : ℝ, Β (ξ * x) • 𝓕 (ă ε L) ξ := by
  have h := (Ŕ ε L).fourierInv_fourier_eq (Į ε L b hL) a
  rw [Real.fourierInv_eq] at h; simpa [mul_comm] using h.symm
end

section
open Finset

lemma Ě (a : ℕ → ℂ) (N q : ℕ) (χ : D q) :
    ñ a N q χ = ∑ n ∈ Icc 1 N, a n * χ (n : Z q) := by
  unfold ñ ô ċ
  simp only [zero_add]
  refine sum_bij (fun n _ => Int.toNat n) ?_ ?_ ?_ ?_
  · intro n hn; have := mem_Ioc.1 hn; exact Ψ.2 ⟨by omega, by omega⟩
  · intro n1 c n2 b h; have := mem_Ioc.1 c; have := mem_Ioc.1 b; omega
  · intro n hn; have := Ψ.1 hn
    exact ⟨(n : ℤ), mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro n hn; have e := (mem_Ioc.1 hn).1
    have d : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [← d]; simp

lemma û (a : ℕ → ℂ) (N : ℕ) :
    ú a N = ą a N := by
  unfold ú ą ċ
  refine sum_bij (fun n _ => Int.toNat n) ?_ ?_ ?_ ?_
  · intro n hn; have := mem_Ioc.1 hn; exact Ψ.2 ⟨by omega, by omega⟩
  · intro n1 c n2 b h; have := mem_Ioc.1 c; have := mem_Ioc.1 b; omega
  · intro n hn; have := Ψ.1 hn
    exact ⟨(n : ℤ), mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

lemma Ÿ (X M N : ℕ) (hX : 2 ≤ X) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    16 + 4 * log ((X : ℝ) + 1) ≤ 40 * log ((X * M * N : ℕ) : ℝ) := by
  have e : X ≤ X * M * N := by simpa [mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul_left X hM) hN
  have f : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have g : (X : ℝ) ≤ ((X * M * N : ℕ) : ℝ) := by exact_mod_cast e
  have a : (1 / 2 : ℝ) ≤ log 2 := by
    have := le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
  have d : (1 / 2 : ℝ) ≤ log ((X * M * N : ℕ) : ℝ) :=
    a.trans (Γ (by norm_num) (by linarith))
  have c : (X : ℝ) + 1 ≤ ((X * M * N : ℕ) : ℝ) ^ 2 := by nlinarith
  have b : log ((X : ℝ) + 1) ≤ 2 * log ((X * M * N : ℕ) : ℝ) := by
    have := Γ (by positivity) c
    simpa [log_pow] using this
  linarith

lemma ğ (X M N Q : ℕ) (a b : ℕ → ℂ)
    (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        Ė a b M N X χ ≤
      (16 + 4 * log ((X : ℝ) + 1)) *
        (√(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
          √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N)) := by
  let ε : ℝ := (log ((X + 1 : ℕ) : ℝ) - log X) / 4
  let A : ℝ := log X + 3 * ε
  have ď : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have f : 0 < ε := by
    dsimp [ε]; have := log_lt_log (by positivity) (show (X : ℝ) < ((X + 1 : ℕ) : ℝ) by push_cast; linarith); linarith
  have ö : 0 < A := by dsimp [A]; linarith [ω X]
  have ò : ε ≤ A := by dsimp [A]; linarith [ω X]
  let t (ξ : ℝ) (c : ℕ → ℂ) (n : ℕ) : ℂ := Β (ξ * log n) • c n
  let P q (χ : D q) (ξ : ℝ) : ℂ := ě (t ξ a) (t ξ b) M N q χ
  let Mf : ℝ → ℝ := Ĉ A ε
  have s : ∀ ξ c L, ú (t ξ c) L = ú c L := fun ξ c L => by
    rw [û, û]
    unfold ą; exact Θ rfl fun n _ => by simp [t]
  have h : ∀ ξ q (χ : D q),
      P q χ ξ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, Β (ξ * log ((m * n : ℕ) : ℝ)) •
        (a m * b n * χ ((m * n : ℕ) : Z q)) := by
    intro ξ q χ; dsimp [P]; unfold ě
    rw [Ě, Ě, sum_mul_sum]
    refine Θ rfl fun m hm => Θ rfl fun n hn => ?_
    have Ć : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := (Ψ.1 hm).1; omega)
    have Ā : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := (Ψ.1 hn).1; omega)
    have ā : Β (ξ * log ((m * n : ℕ) : ℝ)) =
        Β (ξ * log m) * Β (ξ * log n) := by
      rw [Ó, Þ Ć.ne' Ā.ne', mul_add, AddChar.map_add_eq_mul]
    rw [ā]; simp only [t, Û, Circle.coe_mul, Ó, map_mul]; ring
  have i : ∀ q (χ : D q), Continuous (P q χ) := fun q χ => by
    have Ă : P q χ = fun ξ => ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        ((Β (ξ * log ((m * n : ℕ) : ℝ)) : ℂ) * (a m * b n * χ ((m * n : ℕ) : Z q))) := by
      funext ξ; rw [h]; exact Θ rfl fun _ _ => Θ rfl fun _ _ => rfl
    rw [Ă]; refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ => ?_
    exact (Continuous.comp continuous_subtype_val (Ú.comp (continuous_id.mul continuous_const))).mul continuous_const
  have g : Integrable Mf := Ľ A ε ö f
  have e : ∀ ξ, 0 ≤ Mf ξ := ae ö.le f.le
  have d : ∀ q (χ : D q), Integrable fun ξ => Mf ξ * ‖P q χ ξ‖ := fun q χ => by
    let B : ℝ := ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, ‖a m * b n * χ ((m * n : ℕ) : Z q)‖
    refine (g.mul_const B).mono'
      (g.aestronglyMeasurable.mul (i q χ).norm.aestronglyMeasurable)
      (æ volume fun ξ => ?_)
    rw [norm_of_nonneg (τ (e ξ) (Ο _))]
    refine κ ?_ (e ξ)
    rw [h]; exact (ς _ _).trans (Ξ fun m _ => (ς _ _).trans (Ξ fun n _ => by simp))
  have w : ∀ q (χ : D q),
      Ė a b M N X χ ≤ ∫ ξ, Mf ξ * ‖P q χ ξ‖ := fun q χ => by
    refine sup'_le _ _ fun Y hY => ?_
    have Ą : Y ≤ X := Õ (υ.1 hY)
    rcases Y with _ | Y
    · have č : ð a b M N 0 q χ = 0 := by
        unfold ð; refine Ç fun m hm => Ç fun n hn => ?_
        have := (Ψ.1 hm).1; have := (Ψ.1 hn).1; have := Ñ (by omega : 0 < m) (by omega : 0 < n); simp [show ¬ m * n ≤ 0 by omega]
      rw [č, norm_zero]; exact integral_nonneg fun ξ => τ (e ξ) (Ο _)
    · set Y' := Y + 1
      let F := 𝓕 (ă ε (log Y'))
      have Ď : 4 * ε ≤ log ((Y' + 1 : ℕ) : ℝ) - log Y' := by
        have õ : (0 : ℝ) < Y' := by exact_mod_cast (show 1 ≤ Y' by omega)
        have ù : (0 : ℝ) < X := by linarith
        have ì : log ((X + 1 : ℕ) : ℝ) - log X = log (1 + 1 / (X : ℝ)) := by
          rw [← log_div (by positivity) ù.ne']; congr 1; push_cast; field_simp
        have ÿ : log ((Y' + 1 : ℕ) : ℝ) - log Y' = log (1 + 1 / (Y' : ℝ)) := by
          rw [← log_div (by positivity) õ.ne']; congr 1; push_cast; field_simp
        have Č : (1 : ℝ) + 1 / (X : ℝ) ≤ 1 + 1 / (Y' : ℝ) := by gcongr
        dsimp [ε]; rw [show 4 * ((log ((X + 1 : ℕ) : ℝ) - log X) / 4) = log ((X + 1 : ℕ) : ℝ) - log X by ring, ì, ÿ]
        exact Γ (by positivity) Č
      have ø : ∀ k : ℕ, 1 ≤ k → (if k ≤ Y' then (1 : ℂ) else 0) = ∫ ξ, Β (ξ * log k) • F ξ := fun k þ => by
        have ċ : 0 ≤ log k := ω k
        by_cases í : k ≤ Y'
        · rw [if_pos í]
          have Ċ : log k ≤ log Y' := Γ (by exact_mod_cast þ) (by exact_mod_cast í)
          have p : ContinuousAt (ă ε (log Y')) (log k) :=
            (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℂ)) (log k)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) fun y hy =>
                ů ε (log Y') y f hy.1.le hy.2.le)
          rw [← ů ε (log Y') (log k) f (by linarith) (by linarith)]
          exact Ķ ε (log Y') (log k) f (ω Y') p
        · rw [if_neg í]
          have ï : log Y' + 2 * ε < log k := by
            have := Γ (by positivity) (by exact_mod_cast (show Y' + 1 ≤ k by omega) : ((Y' + 1 : ℕ) : ℝ) ≤ k); linarith
          have p : ContinuousAt (ă ε (log Y')) (log k) :=
            (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℂ)) (log k)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ï) fun y hy => Ň ε (log Y') y hy)
          rw [← Ň ε (log Y') (log k) ï]
          exact Ķ ε (log Y') (log k) f (ω Y') p
      have j : Integrable F := Į ε (log Y') f (ω Y')
      have o : ∀ m n : ℕ, Integrable fun ξ =>
          Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) := fun m n => by
        have ì : Integrable fun ξ => Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ :=
          j.norm.mono'
            ((Continuous.comp continuous_subtype_val (Ú.comp (continuous_id.mul continuous_const))).aestronglyMeasurable.mul j.aestronglyMeasurable)
            (æ volume fun ξ => by simp)
        exact ì.mul_const _
      have ü : ð a b M N Y' q χ = ∫ ξ, F ξ * P q χ ξ := by
        unfold ð
        calc _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, ∫ ξ, Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) := by
              refine Θ rfl fun m hm => Θ rfl fun n hn => ?_
              rw [integral_mul_const, ← ø (m * n) (Ñ (Ψ.1 hm).1 (Ψ.1 hn).1)]; split_ifs <;> simp
          _ = ∑ m ∈ Icc 1 M, ∫ ξ, ∑ n ∈ Icc 1 N, Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) :=
              Θ rfl fun m _ => (integral_finsetSum _ fun n _ => o m n).symm
          _ = ∫ ξ, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) :=
              (integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => o m n).symm
          _ = _ := integral_congr_ae (æ volume fun ξ => by
              dsimp only; symm; rw [h, Ä]
              refine Θ rfl fun m _ => ?_; rw [Ä]; refine Θ rfl fun n _ => ?_; simp only [Û]; ring)
      have ô : log Y' + 3 * ε ≤ A := by
        dsimp [A]; linarith [Γ (show (0 : ℝ) < Y' by exact_mod_cast (show 1 ≤ Y' by omega)) (show (Y' : ℝ) ≤ X by exact_mod_cast Ą)]
      have î : ∀ ξ, ‖F ξ * P q χ ξ‖ ≤ Mf ξ * ‖P q χ ξ‖ := fun ξ => by
        rw [Ã]; exact ν (ĕ f (ω Y') ô ξ) (Ο _)
      have v : Integrable fun ξ => ‖F ξ * P q χ ξ‖ :=
        (d q χ).mono' ((j.aestronglyMeasurable.mul (i q χ).aestronglyMeasurable).norm)
          (æ volume fun ξ => by rw [norm_of_nonneg (Ο _)]; exact î ξ)
      rw [ü]
      exact (norm_integral_le_integral_norm _).trans (integral_mono v (d q χ) î)
  let K : ℝ := √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
      √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N)
  have r : (fun ξ => Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖) =
      fun ξ => ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) := by
    funext ξ; rw [Ä]; refine Θ rfl fun q _ => ?_
    rw [← mul_assoc, mul_comm (Mf ξ), mul_assoc, Ä]
  have x : Integrable fun ξ => Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖ := by
    rw [r]; exact integrable_finsetSum _ fun q _ => (integrable_finsetSum _ fun χ _ => d q χ).const_mul _
  have u : ∫ ξ, Mf ξ ≤ 16 + 4 * log ((X : ℝ) + 1) := by
    dsimp [Mf]; rw [a4 A ε ö f ò]
    have ý : 1 / ((X : ℝ) + 1) ≤ log ((X + 1 : ℕ) : ℝ) - log X := by
      have ì := è (show (0 : ℝ) < (X : ℝ) / ((X : ℝ) + 1) by positivity)
      rw [log_div (by positivity) (by positivity)] at ì
      have ÿ : (X : ℝ) / ((X : ℝ) + 1) - 1 = -(1 / ((X : ℝ) + 1)) := by field_simp; ring
      push_cast; linarith
    have z : 1 / (4 * ((X : ℝ) + 1)) ≤ ε := by
      have : 1 / (4 * ((X : ℝ) + 1)) = (1 / ((X : ℝ) + 1)) / 4 := by field_simp
      dsimp [ε]; linarith
    have ó : A ≤ 2 * ((X : ℝ) + 1) := by
      have đ : log X ≤ (X : ℝ) - 1 := è (by positivity)
      have Đ : log ((X + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by
        have := è (show (0 : ℝ) < ((X + 1 : ℕ) : ℝ) by positivity)
        have : ((X + 1 : ℕ) : ℝ) - 1 = (X : ℝ) := by push_cast; ring
        linarith
      dsimp [A, ε]; linarith [ω X]
    have ñ : A / ε ≤ 8 * ((X : ℝ) + 1) ^ 2 :=
      (div_le_div₀ (by positivity) ó (by positivity) z).trans (by field_simp; ring_nf; rfl)
    have ć : log 8 ≤ 6 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, log_pow]
      have := è (show (0 : ℝ) < 2 by norm_num); push_cast; linarith
    have ĉ : log (A / ε) ≤ 6 + 2 * log ((X : ℝ) + 1) := by
      calc log (A / ε) ≤ log (8 * ((X : ℝ) + 1) ^ 2) := Γ (by positivity) ñ
        _ = log 8 + 2 * log ((X : ℝ) + 1) := by rw [Þ (by norm_num) (by positivity), log_pow]; ring
        _ ≤ _ := by linarith
    linarith
  calc _ ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ∫ ξ, Mf ξ * ‖P q χ ξ‖ :=
        Ξ fun q _ => κ (Ξ fun χ _ => w q χ) (by positivity)
    _ = ∑ q ∈ Icc 1 Q, ∫ ξ, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) :=
        Θ rfl fun q _ => by rw [← integral_finsetSum _ fun χ _ => d q χ, ← integral_const_mul]
    _ = ∫ ξ, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) :=
        (integral_finsetSum _ fun q _ => (integrable_finsetSum _ fun χ _ => d q χ).const_mul _).symm
    _ = ∫ ξ, Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖ := by rw [← r]
    _ ≤ ∫ ξ, Mf ξ * K := integral_mono x (g.mul_const K) fun ξ =>
        κ (by simpa only [K, P, s] using ų M N Q (t ξ a) (t ξ b) hQ) (e ξ)
    _ = (∫ ξ, Mf ξ) * K := integral_mul_const K _
    _ ≤ (16 + 4 * log ((X : ℝ) + 1)) * K := ν u (by dsimp [K]; positivity)
def a5 {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (b : ℕ) : ArithmeticFunction R :=
  ⟨fun n => if n ≤ b then a n else 0, by simp⟩
@[simp]
def Đ (u : ℕ) : ArithmeticFunction ℝ :=
  a5 Λ u
def ň (v : ℕ) : ArithmeticFunction ℝ :=
  a5 μ v
def ģ (v : ℕ) : ArithmeticFunction ℝ :=
  ň v * ArithmeticFunction.log
def Ĥ (u v : ℕ) : ArithmeticFunction ℝ :=
  Đ u * ň v * ζ
def ĥ (u v : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.log - Đ u * ζ) *
    (μ - ň v)
def Ċ (a : ArithmeticFunction ℝ)
    (y : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Icc 1 y, (a n : ℂ) * f n
def ř (y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ Λ y f
def ľ (v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (ģ v) y f
def Ł (u v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (Ĥ u v) y f
def Ĭ (u v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (ĥ u v) y f
def Ź (u y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (Đ u) y f

lemma ap (u v : ℕ) :
    Λ =
      ģ v - Ĥ u v + ĥ u v + Đ u := by
  have a :
      ζ *
          μ = 1 :=
    ArithmeticFunction.coe_zeta_mul_coe_moebius
  calc
    Λ =
        ArithmeticFunction.log *
          μ :=
      ArithmeticFunction.log_mul_moebius_eq_vonMangoldt.symm
    _ = ģ v - Ĥ u v + ĥ u v + Đ u := by
      calc
        ArithmeticFunction.log *
            μ =
          ģ v - Ĥ u v + ĥ u v + Đ u +
            Đ u *
              (ζ *
                μ - 1) := by
            unfold ģ Ĥ ĥ
            ring
        _ = _ := by rw [a]; simp
lemma b3 (v n : ℕ) :
    ģ v n =
      ∑ pr ∈ β n,
        (if pr.1 ≤ v then
          (μ pr.1)
        else 0) * log pr.2 := by
  unfold ģ
  rw [θ]
  apply Θ rfl
  intro pr a
  simp [ň, a5, ArithmeticFunction.log_apply]
lemma b4 (u v n : ℕ) :
    Ĥ u v n =
      ∑ pr ∈ β n,
        (∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then Λ fc.1 else 0) *
            (if fc.2 ≤ v then
              (μ fc.2)
            else 0)) *
          (ζ pr.2) := by
  unfold Ĥ
  rw [θ]
  apply Θ rfl
  intro pr b
  apply congrArg (fun value : ℝ =>
    value * (ζ pr.2))
  rw [θ]
  apply Θ rfl
  intro fc a
  simp [Đ, ň, a5]
lemma ź (u : ℕ) :
    ArithmeticFunction.log - Đ u * ζ =
      (Λ - Đ u) * ζ := by
  rw [← Ù]
  ring
lemma b5 (u v n : ℕ) :
    ĥ u v n =
      ∑ pr ∈ β n,
        (∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then 0 else Λ fc.1) *
            (ζ fc.2)) *
          (if pr.2 ≤ v then 0 else
            (μ pr.2)) := by
  rw [ĥ, ź]
  rw [θ]
  apply Θ rfl
  intro pr f
  have c :
      ((Λ - Đ u) *
          ζ) pr.1 =
        ∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then 0 else Λ fc.1) *
            (ζ fc.2) := by
    rw [θ]
    apply Θ rfl
    intro fc e
    have d :
        (Λ - Đ u) fc.1 =
          if fc.1 ≤ u then 0 else Λ fc.1 := by
      change Λ fc.1 -
        (if fc.1 ≤ u then Λ fc.1 else 0) = _
      by_cases a : fc.1 ≤ u <;> simp [a]
    rw [d]
  have b :
      (μ - ň v) pr.2 =
        if pr.2 ≤ v then 0 else
          (μ pr.2) := by
    change (μ pr.2) -
      (if pr.2 ≤ v then
        (μ pr.2) else 0) = _
    by_cases a : pr.2 ≤ v <;> simp [a]
  rw [c, b]

lemma b6 {X u M N Q A B : ℝ} (hX : 0 ≤ X) (hu : 0 < u) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hQ : 0 ≤ Q) (g : M * N ≤ X) (c : u ≤ 2 * M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (e : 4 * M ^ 2 * N * Q ^ 2 ≤ 4 * A ^ 2) (h : X * Q / √u ≤ B) :
    √(((2 * M + Q ^ 2) * (2 * M)) * ((N + Q ^ 2) * N)) ≤ 2 * X + 2 * B + 2 * A + 2 * (√X * Q ^ 2) := by
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have j : 4 * M ^ 2 * N ^ 2 ≤ 4 * X ^ 2 := by nlinarith [τ hM hN]
  have k : 2 * M * N ^ 2 * Q ^ 2 ≤ 4 * B ^ 2 := by
    have b : M * N ^ 2 * u ≤ 2 * X ^ 2 := by
      have := κ c (show 0 ≤ M * N ^ 2 by positivity)
      nlinarith [τ hM hN]
    have a := (le_div_iff₀ hu).2 b
    have f : 2 * M * N ^ 2 * Q ^ 2 ≤ 4 * (X * Q / √u) ^ 2 := by
      rw [div_pow, mul_pow, à hu.le]
      calc 2 * M * N ^ 2 * Q ^ 2 = 2 * (M * N ^ 2) * Q ^ 2 := by ring
        _ ≤ 2 * (2 * X ^ 2 / u) * Q ^ 2 := ν (κ a (by norm_num)) (Ρ _)
        _ = 4 * (X ^ 2 * Q ^ 2 / u) := by ring
    nlinarith [show 0 ≤ X * Q / √u by positivity]
  have i : 2 * M * N * Q ^ 4 ≤ 4 * (√X * Q ^ 2) ^ 2 := by
    rw [mul_pow, à hX]; nlinarith [å hQ 4]
  have d : ((2 * M + Q ^ 2) * (2 * M)) * ((N + Q ^ 2) * N) =
      4 * M ^ 2 * N ^ 2 + 4 * M ^ 2 * N * Q ^ 2 + 2 * M * N ^ 2 * Q ^ 2 + 2 * M * N * Q ^ 4 := by ring
  rw [d]; nlinarith [show 0 ≤ √X * Q ^ 2 by positivity]

lemma ţ (a b : ℕ → ℂ) (X Q : ℕ) (hX : 2 ≤ X) (hQ : 1 ≤ Q)
    (P : ℕ → Prop) [DecidablePred P] (ú : a 1 = 0)
    (ha : ∀ m, 1 ≤ m → ‖a m‖ ≤ log m) (hb : ∀ n, 1 ≤ n → n ≤ X → ‖b n‖ ≤ 1)
    (ì : ∀ k ≤ Nat.log 2 X, ¬ P k →
      ∀ m, 2 ^ k < m → m ≤ 2 * 2 ^ k → ∀ n, 1 ≤ n → n ≤ X / 2 ^ k → a m * b n = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (z : ∀ k ≤ Nat.log 2 X, P k →
      √((((2 * (2 ^ k : ℕ) : ℝ) + (Q : ℝ) ^ 2) * (2 * (2 ^ k : ℕ) : ℝ)) *
        ((((X / 2 ^ k : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ((X / 2 ^ k : ℕ) : ℝ))) ≤ C) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) ≤
      11520 * log X ^ 3 * C := by
  let K := (range (Nat.log 2 X + 1)).filter P
  let c (k m : ℕ) : ℂ := if 2 ^ k < m ∧ m ≤ 2 * 2 ^ k then a m else 0
  have v : ∀ Y ≤ X, ∀ q (χ : D q),
      ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) =
        ∑ k ∈ K, ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) Y q χ := by
    intro Y hYX q χ
    have ô : ∀ m ∈ Icc 1 Y, a m = ∑ k ∈ range (Nat.log 2 X + 1), c k m := by
      intro m hm
      have ā := (Ψ.1 hm).1; have Ă : m ≤ X := (Ψ.1 hm).2.trans hYX
      by_cases t : m = 1
      · subst t; rw [ú]; symm; refine Ç fun k _ => ?_
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega); simp [c]
      · set r := Nat.log 2 (m - 1)
        have g : 2 ^ r < m := by have := Ü 2 (show m - 1 ≠ 0 by omega); dsimp [r]; omega
        have ù : m ≤ 2 * 2 ^ r := by have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m - 1); rw [pow_succ'] at this; dsimp [r]; omega
        rw [sum_eq_single r]
        · simp [c, g, ù]
        · intro k _ hk; simp only [c, ite_eq_right_iff]; intro ⟨t', ò'⟩; exfalso; apply hk
          exact (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩) |>.2 ⟨by omega, by rw [pow_succ']; omega⟩).symm
        · intro h; exact absurd (υ.2 (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))) h
    have t : ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) =
        ∑ k ∈ range (Nat.log 2 X + 1),
          ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) := by
      calc _ = ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), (∑ k ∈ range (Nat.log 2 X + 1), c k m) * b n * χ ((m * n : ℕ) : Z q) :=
            Θ rfl fun m hm => Θ rfl fun n _ => by rw [← ô m hm]
        _ = ∑ m ∈ Icc 1 Y, ∑ k ∈ range (Nat.log 2 X + 1), ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) :=
            Θ rfl fun m _ => by simp_rw [Å]; exact â
        _ = _ := â
    rw [t]
    have ò : ∀ k ∈ range (Nat.log 2 X + 1),
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) =
          ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) Y q χ := by
      intro k _; unfold ð
      rw [sum_sigma', sum_sigma']
      refine sum_bij_ne_zero (fun x _ _ => x) ?_ (fun _ _ _ _ _ _ h => h) ?_ ?_
      · rintro ⟨m, n⟩ hx hne; simp only [mem_sigma, Ψ] at hx ⊢
        have g : 2 ^ k < m ∧ m ≤ 2 * 2 ^ k := by by_contra hc; simp [c, hc] at hne
        have d : m * n ≤ Y := by simpa [Ð] using (À (by omega : 0 < m)).1 hx.2.2
        have ó : n ≤ X / 2 ^ k := (À (by positivity)).2 (by
          calc n * 2 ^ k ≤ n * m := Nat.mul_le_mul_left n g.1.le
            _ = m * n := Ð n m
            _ ≤ X := d.trans hYX)
        exact ⟨⟨hx.1.1, g.2⟩, ⟨hx.2.1, ó⟩⟩
      · rintro ⟨m, n⟩ hy hne; simp only [mem_sigma, Ψ] at hy
        have d : m * n ≤ Y := by by_contra hc; simp [hc] at hne
        refine ⟨⟨m, n⟩, mem_sigma.2 ⟨Ψ.2 ⟨hy.1.1, (Ö m (by omega : 0 < n)).trans d⟩,
          Ψ.2 ⟨hy.2.1, (À (by omega : 0 < m)).2 (by simpa [Ð] using d)⟩⟩,
          by simpa [d] using hne, rfl⟩
      · rintro ⟨m, n⟩ hx _; simp only [mem_sigma, Ψ] at hx
        have d : m * n ≤ Y := by simpa [Ð] using (À (by omega : 0 < m)).1 hx.2.2
        simp [d]
    rw [Θ rfl ò]; symm
    refine sum_subset (filter_subset _ _) fun k hk ï => ?_
    unfold ð
    refine Ç fun m _ => Ç fun n hn => ?_
    by_cases e : 2 ^ k < m ∧ m ≤ 2 * 2 ^ k
    · simp [c, e, ì k (Nat.lt_succ_iff.1 (υ.1 hk)) (fun hp => ï (Ω.2 ⟨hk, hp⟩)) m e.1 e.2 n (Ψ.1 hn).1 (Ψ.1 hn).2]
    · simp [c, e]
  have i : ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) ≤
      ∑ k ∈ K, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ := by
    calc _ ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
            ∑ k ∈ K, Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ :=
          Ξ fun q _ => κ (Ξ fun χ _ =>
            sup'_le _ _ fun Y hY => by
              rw [v Y (Õ (υ.1 hY)) q χ]
              exact (ς _ _).trans (Ξ fun k _ =>
                ã (f := fun y => ‖ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) y q χ‖) hY)) (by positivity)
      _ = _ := by simp_rw [â (s := ë _), Ä]; exact â
  have ö : 0 ≤ log X := ω X
  have p : ∀ k ∈ K, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ ≤ 2880 * log X ^ 2 * C := by
    intro k hk
    have o : k ≤ Nat.log 2 X := Nat.lt_succ_iff.1 (υ.1 (Ω.1 hk).1)
    let M : ℕ := 2 * 2 ^ k; let N : ℕ := X / 2 ^ k
    have j := ğ X M N Q (c k) b hX hQ
    rw [û, û] at j
    have õ : ą (c k) M ≤ (M : ℝ) * log M ^ 2 := by
      calc ∑ m ∈ Icc 1 M, ‖c k m‖ ^ 2 ≤ ∑ _m ∈ Icc 1 M, log M ^ 2 := Ξ fun m hm => by
            have ø : ‖c k m‖ ≤ log M := by
              by_cases î : 2 ^ k < m ∧ m ≤ M
              · dsimp [c]; rw [if_pos î]
                exact (ha m (Ψ.1 hm).1).trans (Γ (by exact_mod_cast (Ψ.1 hm).1) (by exact_mod_cast î.2))
              · rw [show c k m = 0 by simp [c, M, î], norm_zero]; exact ω _
            exact Α (Ο _) ø 2
        _ = _ := by simp
    have ñ : ą b N ≤ N := by
      calc ∑ n ∈ Icc 1 N, ‖b n‖ ^ 2 ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := Ξ fun n hn => by
            have := hb n (Ψ.1 hn).1 ((Ψ.1 hn).2.trans (Nat.div_le_self X _))
            nlinarith [Ο (b n)]
        _ = _ := by simp
    have ý : 16 + 4 * log ((X : ℝ) + 1) ≤ 40 * log X := by
      simpa using Ÿ X 1 1 hX (by norm_num) (by norm_num)
    have ü : log M ≤ 2 * log X := by
      have í : 2 ^ k ≤ X := (Nat.pow_le_pow_right (by omega) o).trans (Ü 2 (by omega))
      dsimp [M]; rw [Ó, Nat.cast_ofNat, Þ (by norm_num) (by positivity)]
      linarith [Γ (by norm_num) (show (2 : ℝ) ≤ X by exact_mod_cast hX),
        Γ (by positivity) (show ((2 ^ k : ℕ) : ℝ) ≤ X by exact_mod_cast í)]
    have u : √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ą (c k) M) *
        √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ą b N) ≤ 36 * log M * C := by
      calc _ ≤ √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ((M : ℝ) * log M ^ 2)) *
              √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * N) :=
            σ (Υ (κ õ (by positivity)))
              (Υ (κ ñ (by positivity))) (Τ _) (Τ _)
        _ = 36 * log M * √((((M : ℝ) + (Q : ℝ) ^ 2) * M) * (((N : ℝ) + (Q : ℝ) ^ 2) * N)) := by
            rw [← sqrt_mul (by positivity),
              show 36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ((M : ℝ) * log M ^ 2) * (36 * ((N : ℝ) + (Q : ℝ) ^ 2) * N) =
                (36 * log M) ^ 2 * ((((M : ℝ) + (Q : ℝ) ^ 2) * M) * (((N : ℝ) + (Q : ℝ) ^ 2) * N)) by ring,
              sqrt_mul (Ρ _), sqrt_sq (by have := ω M; positivity)]
        _ ≤ 36 * log M * C := by
            refine κ ?_ (by have := ω M; positivity)
            simpa [M, N, Ó, Nat.cast_ofNat] using z k o (Ω.1 hk).2
    calc _ ≤ (16 + 4 * log ((X : ℝ) + 1)) * (36 * log M * C) :=
          j.trans (κ u (by have := Ý (show (1 : ℝ) ≤ X + 1 by linarith [show (2 : ℝ) ≤ X by exact_mod_cast hX]); positivity))
      _ ≤ (40 * log X) * (36 * (2 * log X) * C) := by gcongr
      _ = 2880 * log X ^ 2 * C := by ring
  have w : (K.card : ℝ) ≤ 4 * log X := by
    have þ : (Nat.log 2 X : ℝ) * log 2 ≤ log X := by
      simpa [log_pow] using Γ (by positivity) (show ((2 : ℝ) ^ Nat.log 2 X) ≤ X by exact_mod_cast Ü 2 (by omega))
    have ÿ : (1 / 2 : ℝ) ≤ log 2 := by have := le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
    have Ā : (K.card : ℝ) ≤ Nat.log 2 X + 1 := by exact_mod_cast (card_filter_le _ _).trans (by simp)
    nlinarith [Γ (by norm_num) (show (2 : ℝ) ≤ X by exact_mod_cast hX)]
  calc _ ≤ ∑ _k ∈ K, (2880 * log X ^ 2 * C) := i.trans (Ξ p)
    _ = (K.card : ℝ) * (2880 * log X ^ 2 * C) := by simp
    _ ≤ (4 * log X) * (2880 * log X ^ 2 * C) := ν w (by positivity)
    _ = 11520 * log X ^ 3 * C := by ring

def Ć (u v X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖Ĭ u v Y (fun n => χ (n : Z q))‖
def ń (u v X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u v X q χ
def Ġ (X u Q : ℕ) : ℝ :=
  2 * (X : ℝ) + 4 * ((X : ℝ) * Q / √u) + 2 * (√X * (Q : ℝ) ^ 2)
lemma Ť (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ń u u X Q ≤ 11520 * log X ^ 3 * Ġ X u Q := by
  let a (m : ℕ) : ℂ := ((∑ p ∈ β m,
    (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 : ℝ) : ℂ)
  let b (n : ℕ) : ℂ := if n ≤ u then 0 else ((μ n : ℝ) : ℂ)
  have s : ∀ Y q (χ : D q),
      Ĭ u u Y (fun n => χ (n : Z q)) =
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) := by
    intro Y q χ; unfold Ĭ Ċ
    simp_rw [b5, Ê, Ë, Å]
    rw [← č (fun m n => a m * b n * χ ((m * n : ℕ) : Z q)) Y]
    refine Θ rfl fun k _ => Θ rfl fun p hp => ?_
    rw [(γ.1 hp).1]; dsimp [a, b]; by_cases h : p.2 ≤ u <;> simp [h]
  have d : ń u u X Q = ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) := by
    unfold ń Ć; simp_rw [s]
  rw [d]
  have e : ∀ m ≤ u, a m = 0 := fun m hm => by
    dsimp [a]; rw [Complex.ofReal_eq_zero]; refine Ç fun p hp => ?_
    have : p.1 ≤ u := ((Ö p.1 (Á (η hp))).trans_eq (γ.1 hp).1).trans hm
    simp [this]
  refine ţ a b X Q hX hQ (fun k => u < 2 * 2 ^ k ∧ u < X / 2 ^ k)
    (e 1 hu) ?_ ?_ ?_ (Ġ X u Q) (by unfold Ġ; positivity) ?_
  · intro m _
    have v : 0 ≤ ∑ p ∈ β m, (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 :=
      Æ fun p hp => by by_cases h : p.1 ≤ u <;> simp [h, Μ (η hp)]
    have r : ∑ p ∈ β m, (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 ≤ log m := by
      calc _ ≤ ∑ p ∈ β m, Λ p.1 * ζ p.2 :=
            Ξ fun p hp => by by_cases h : p.1 ≤ u <;> simp [h, Μ (η hp)]
        _ = (Λ * ζ) m := (θ (f := Λ) (g := ζ) (n := m)).symm
        _ = log m := by rw [Ù]; rfl
    simpa only [a, É, norm_eq_abs, ψ v] using r
  · intro n _ _; dsimp [b]; by_cases h : n ≤ u
    · simp [h]
    · rw [if_neg h]; rcases Κ n with h0 | h0 | h0 <;> simp [h0]
  · intro k _ x m _ z n _ y
    by_cases w : u < 2 * 2 ^ k
    · simp [b, show n ≤ u by omega]
    · simp [e m (by omega)]
  · intro k _ ⟨w, h2⟩
    have t : ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) ≤ X := by exact_mod_cast (show 2 ^ k * (X / 2 ^ k) ≤ X by simpa [Ð] using Nat.div_mul_le_self X (2 ^ k))
    have c : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have j : 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 ≤ 4 * ((X : ℝ) * Q / √u) ^ 2 := by
      have o : ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * u ≤ (X : ℝ) ^ 2 := by
        calc _ ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) :=
              κ (by exact_mod_cast h2.le) (by positivity)
          _ = (((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ)) ^ 2 := by ring
          _ ≤ (X : ℝ) ^ 2 := by nlinarith [show (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) by positivity]
      have i := (le_div_iff₀ c).2 o
      rw [div_pow, mul_pow, à c.le]
      calc 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 =
            4 * (((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ)) * (Q : ℝ) ^ 2 := by ring
        _ ≤ 4 * ((X : ℝ) ^ 2 / u) * (Q : ℝ) ^ 2 := ν (κ i (by norm_num)) (Ρ _)
        _ = 4 * ((X : ℝ) ^ 2 * (Q : ℝ) ^ 2 / u) := by ring
    have ì := b6 (by positivity) c (by positivity) (by positivity) (by positivity)
      t (by exact_mod_cast w.le) (by positivity) (by positivity) j le_rfl
    unfold Ġ; linarith

def ö (_ : ℤ) : ℂ := 1
lemma ĭ
    {q : ℕ} [NeZero q] (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    ‖î ö M N q u‖ =
      ‖ò N (ø u : ℝ)‖ := by
  have a : q ∈ Icc 1 q :=
    Ψ.2 ⟨NeZero.pos q, le_rfl⟩
  rw [Ē a
    ö M N u]
  simp [Ă, ÿ,
    ö, ò, í]
lemma ax {q : ℕ} [NeZero q] (hq : 1 < q) (u : (Z q)ˣ) :
    0 < u.1.val := by
  have a := ł u
  have c : Ne u.1.val 0 := by
    intro b
    have : q = 1 := by simpa [b] using a
    omega
  exact Á c
lemma ŭ (N : ℕ) {q : ℕ} [NeZero q]
    (hq : 1 < q) (u : (Z q)ˣ) :
    ‖ò N (ø u : ℝ)‖ ≤
      ((q : ℝ) / 2) *
        (((u.1.val : ℝ))⁻¹ + ((q - u.1.val : ℕ) : ℝ)⁻¹) := by
  have e : 0 < (q : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
  have g : 0 < u.1.val := ax hq u
  have i : 0 < (u.1.val : ℝ) := by exact_mod_cast g
  have c : u.1.val < q := ZMod.val_lt u.val
  have n : u.1.val ≤ q := c.le
  have h : 0 < q - u.1.val := Nat.sub_pos_of_lt c
  have j : 0 < ((q - u.1.val : ℕ) : ℝ) := by exact_mod_cast h
  have d : (ø u : ℝ) = (u.1.val : ℝ) / (q : ℝ) := by
    unfold ø
    push_cast
    rfl
  have b : 0 < (ø u : ℝ) := by rw [d]; positivity
  have m : (ø u : ℝ) < 1 := by
    rw [d, div_lt_one e]
    exact_mod_cast c
  have o := Ĵ (N := N)
    b.ne' (by rw [abs_of_pos b]; exact m)
  apply o.trans
  rw [þ, abs_of_pos b]
  by_cases k : (ø u : ℝ) ≤ 1 - (ø u : ℝ)
  · rw [min_eq_left k, d]
    have a : 1 / (2 * ((u.1.val : ℝ) / (q : ℝ))) =
        ((q : ℝ) / 2) * (u.1.val : ℝ)⁻¹ := by
      field_simp [e.ne', i.ne']
    rw [a]
    exact κ
      (le_add_of_nonneg_right (inv_nonneg.2 j.le)) (by positivity)
  · rw [min_eq_right (le_of_not_ge k), d]
    have f : 1 - (u.1.val : ℝ) / (q : ℝ) =
        ((q - u.1.val : ℕ) : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub n]
      field_simp [e.ne']
    rw [f]
    have a : 1 / (2 * (((q - u.1.val : ℕ) : ℝ) / (q : ℝ))) =
        ((q : ℝ) / 2) * ((q - u.1.val : ℕ) : ℝ)⁻¹ := by
      field_simp [e.ne', j.ne']
    rw [a]
    exact κ
      (le_add_of_nonneg_left (inv_nonneg.2 i.le)) (by positivity)
def ĉ (q a : ℕ) : ℝ :=
  ((q : ℝ) / 2) * (((a : ℝ))⁻¹ + ((q - a : ℕ) : ℝ)⁻¹)
def ũ (q : ℕ) : Finset ℕ :=
  univ.image fun u : (Z q)ˣ => u.1.val
lemma aq {q : ℕ} [NeZero q] (hq : 1 < q) :
    ũ q ⊆ Ico 1 q := by
  intro a ha
  rw [ũ] at ha
  rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩
  exact mem_Ico.2 ⟨ax hq u, ZMod.val_lt u.val⟩
lemma Ś {q : ℕ} [NeZero q] :
    ∑ u : (Z q)ˣ, ĉ q u.1.val =
      ∑ a ∈ ũ q, ĉ q a := by
  rw [ũ]
  symm
  apply sum_image
  intro u hu v hv b
  apply Units.ext
  exact ZMod.val_injective q b
lemma Ů (q : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ Ico 1 q, ĉ q a =
      (q : ℝ) * (harmonic (q - 1) : ℝ) := by
  have d :
      (∑ a ∈ Ico 1 q, ((q - a : ℕ) : ℝ)⁻¹) =
        ∑ a ∈ Ico 1 q, (a : ℝ)⁻¹ := by
    simpa using
      (Finset.sum_Ico_reflect (fun a : ℕ => (a : ℝ)⁻¹) 1
        (m := q) (n := q) (by omega))
  have c : Ico 1 q = Icc 1 (q - 1) := by
    ext a
    simp only [mem_Ico, Ψ]
    omega
  have b :
      (∑ a ∈ Ico 1 q, (a : ℝ)⁻¹) =
        (harmonic (q - 1) : ℝ) := by
    rw [c, harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  unfold ĉ
  rw [← Ä]
  rw [È]
  rw [d, b]
  ring
lemma ť (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q) :
    ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ ≤
      (q : ℝ) * (harmonic (q - 1) : ℝ) := by
  calc
    (∑ u : (Z q)ˣ,
        ‖î ö M N q u‖) =
        ∑ u : (Z q)ˣ, ‖ò N (ø u : ℝ)‖ := by
      apply Θ rfl
      intro u hu
      exact ĭ M N u
    _ ≤ ∑ u : (Z q)ˣ, ĉ q u.1.val := by
      apply Ξ
      intro u hu
      exact ŭ N hq u
    _ = ∑ a ∈ ũ q, ĉ q a :=
      Ś
    _ ≤ ∑ a ∈ Ico 1 q, ĉ q a := by
      apply Φ (aq hq)
      intro a c b
      unfold ĉ
      positivity
    _ = (q : ℝ) * (harmonic (q - 1) : ℝ) :=
      Ů q hq.le
lemma Ż (q : ℕ) (hq : 1 < q) :
    (harmonic (q - 1) : ℝ) ≤ 2 * log (2 * (q : ℝ)) := by
  have g : 1 ≤ q := hq.le
  have b : 0 < q - 1 := Nat.sub_pos_of_lt hq
  have c : 0 < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast b
  have d : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.sub_le q 1
  have f : log ((q - 1 : ℕ) : ℝ) ≤ log (q : ℝ) :=
    Γ c d
  have i : 0 ≤ log (q : ℝ) := Ý (by exact_mod_cast g)
  have e : (1 / 2 : ℝ) ≤ log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have a : log (2 * (q : ℝ)) =
      log 2 + log (q : ℝ) := by
    rw [Þ (by norm_num : Ne (2 : ℝ) 0)]
    exact_mod_cast (Ò (lt_trans Nat.zero_lt_one hq))
  calc
    (harmonic (q - 1) : ℝ) ≤ 1 + log ((q - 1 : ℕ) : ℝ) :=
      harmonic_le_one_add_log (q - 1)
    _ ≤ 2 * log (2 * (q : ℝ)) := by
      rw [a]
      linarith
lemma aa (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q) :
    ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ ≤
      2 * (q : ℝ) * log (2 * (q : ℝ)) := by
  calc
    _ ≤ (q : ℝ) * (harmonic (q - 1) : ℝ) :=
      ť M N hq
    _ ≤ (q : ℝ) * (2 * log (2 * (q : ℝ))) := by
      exact κ (Ż q hq) (by positivity)
    _ = 2 * (q : ℝ) * log (2 * (q : ℝ)) := by ring
lemma Ņ (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : D q) :
    ‖ù
        (î ö M N q) χ‖ ≤
      2 * (q : ℝ) * log (2 * (q : ℝ)) := by
  unfold ù
  calc
    ‖∑ u : (Z q)ˣ,
        î ö M N q u *
          χ (u : Z q)‖ ≤
        ∑ u : (Z q)ˣ,
          ‖î ö M N q u *
            χ (u : Z q)‖ := ς _ _
    _ = ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ := by
      apply Θ rfl
      intro u hu
      rw [Ã, DirichletCharacter.unit_norm_eq_one, mul_one]
    _ ≤ _ := aa M N hq
lemma bn {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : D q}
    (g : IsPrimitive χ) (M : ℤ) (N : ℕ) :
    ‖ô ö M N q χ‖ ≤
      2 * √ (q : ℝ) * log (2 * (q : ℝ)) := by
  have d : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact g
  have b : 0 ≤ (q : ℝ) := by positivity
  have c : 0 < √ (q : ℝ) := sqrt_pos.2 (by
    exact_mod_cast (lt_trans Nat.zero_lt_one hq))
  have f : ‖gaussSum χ⁻¹ Ε‖ = √ (q : ℝ) := by
    have i := ļ d
    nlinarith [à b, Ο (gaussSum χ⁻¹ Ε),
      Τ (q : ℝ)]
  have a := congrArg norm
    (ĵ g ö M N)
  rw [Ã, f] at a
  have h := Ņ M N hq χ⁻¹
  have e :
      √ (q : ℝ) *
          ‖ô ö M N q χ‖ ≤
        √ (q : ℝ) *
          (2 * √ (q : ℝ) * log (2 * (q : ℝ))) := by
    calc
      _ = ‖ù
          (î ö M N q) χ⁻¹‖ := a
      _ ≤ 2 * (q : ℝ) * log (2 * (q : ℝ)) := h
      _ = √ (q : ℝ) *
          (2 * √ (q : ℝ) * log (2 * (q : ℝ))) := by
        let L : ℝ := log (2 * (q : ℝ))
        change 2 * (q : ℝ) * L =
          √ (q : ℝ) * (2 * √ (q : ℝ) * L)
        calc
          2 * (q : ℝ) * L =
              2 * (√ (q : ℝ) * √ (q : ℝ)) * L := by
            rw [é b]
          _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_left c).1 e

lemma a0 {q : ℕ} (hq : 1 < q) {χ : D q}
    (a : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ (n : Z q)‖ ≤ 2 * √q * log (2 * q) := by
  have : NeZero q := ⟨by omega⟩
  have h := bn hq a 0 N
  have b : ô ö 0 N q χ = ∑ n ∈ Icc 1 N, χ (n : Z q) := by
    change ñ (fun _ => (1 : ℂ)) N q χ = _
    simpa using Ě (fun _ => (1 : ℂ)) N q χ
  rwa [b] at h

lemma ar {q : ℕ} (hq : 1 < q) {χ : D q}
    (e : χ.IsPrimitive) {L X : ℕ} (o : L ≤ X) :
    ‖∑ n ∈ Icc 1 L, (log n : ℂ) * χ (n : Z q)‖ ≤
      4 * √q * log (2 * q) * log ((X + 1 : ℕ) : ℝ) := by
  let S (k : ℕ) : ℂ := ∑ n ∈ Icc 1 k, χ (n : Z q)
  let PV : ℝ := 2 * √q * log (2 * q)
  have i : 0 ≤ PV := by
    have : (1 : ℝ) ≤ 2 * q := by exact_mod_cast (show 1 ≤ 2 * q by omega)
    dsimp [PV]; have := Ý this; positivity
  have g : ∀ k : ℕ, ‖S k‖ ≤ PV := fun k => a0 hq e k
  have a : ∀ k : ℕ, ∑ n ∈ Icc 1 k, (log n : ℂ) * χ (n : Z q) =
      (log k : ℂ) * S k - ∑ j ∈ Icc 1 (k - 1), ((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j := by
    intro k; induction k with
    | zero => simp [S]
    | succ k ih =>
      rcases k with _ | k
      · simp [S]
      · rw [sum_Icc_succ_top (by omega), ih]
        have f : χ ((k + 1 + 1 : ℕ) : Z q) = S (k + 2) - S (k + 1) := by
          dsimp [S]; rw [sum_Icc_succ_top (by omega)]; ring
        rw [f, show k + 1 + 1 - 1 = (k + 1 - 1) + 1 by omega,
          sum_Icc_succ_top (by omega), show k + 1 - 1 + 1 = k + 1 by omega]
        push_cast; ring
  have c : ∀ k : ℕ, 1 ≤ k → ∑ j ∈ Icc 1 (k - 1), (log ((j + 1 : ℕ) : ℝ) - log j) = log k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · rw [show k + 1 + 1 - 1 = (k + 1 - 1) + 1 by omega, sum_Icc_succ_top (by omega),
          ih (by omega), show k + 1 - 1 + 1 = k + 1 by omega]; ring
  rcases L with _ | L
  · simp only [show Icc 1 0 = ∅ by decide, sum_empty, norm_zero]
    exact τ (by dsimp [PV] at i; linarith) (ω (X + 1))
  · rw [a (L + 1)]
    have b : log ((L + 1 : ℕ) : ℝ) ≤ log ((X + 1 : ℕ) : ℝ) :=
      Γ (by positivity) (by exact_mod_cast (show L + 1 ≤ X + 1 by omega))
    have p : ‖(log ((L + 1 : ℕ) : ℝ) : ℂ) * S (L + 1)‖ ≤ log ((L + 1 : ℕ) : ℝ) * PV := by
      rw [Ã, É, norm_eq_abs, ψ (ω _)]
      exact κ (g _) (ω _)
    have r : ‖∑ j ∈ Icc 1 L, ((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j‖ ≤ log ((L + 1 : ℕ) : ℝ) * PV := by
      calc _ ≤ ∑ j ∈ Icc 1 L, ‖((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j‖ := ς _ _
        _ ≤ ∑ j ∈ Icc 1 L, (log ((j + 1 : ℕ) : ℝ) - log j) * PV := by
          refine Ξ fun j hj => ?_
          have d : 0 ≤ log ((j + 1 : ℕ) : ℝ) - log j := by
            have m : 0 < j := by have := (Ψ.1 hj).1; omega
            have := Γ (show (0 : ℝ) < j by exact_mod_cast m) (show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ j)
            linarith
          rw [Ã, É, norm_eq_abs, ψ d]
          exact κ (g j) d
        _ = (∑ j ∈ Icc 1 L, (log ((j + 1 : ℕ) : ℝ) - log j)) * PV := (Å ..).symm
        _ = log ((L + 1 : ℕ) : ℝ) * PV := by
          have h := c (L + 1) (by omega)
          simp only [Nat.add_sub_cancel] at h; rw [h]
    calc _ ≤ ‖(log ((L + 1 : ℕ) : ℝ) : ℂ) * S (L + 1)‖ + ‖∑ j ∈ Icc 1 L, ((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j‖ := norm_sub_le _ _
      _ ≤ 2 * PV * log ((L + 1 : ℕ) : ℝ) := by linarith
      _ ≤ 2 * PV * log ((X + 1 : ℕ) : ℝ) := κ b (by positivity)
      _ = 4 * √q * log (2 * q) * log ((X + 1 : ℕ) : ℝ) := by dsimp [PV]; ring

def ó (u v m : ℕ) : ℝ :=
  ∑ p ∈ β m,
    (if p.1 ≤ u then Λ p.1 else 0) * (if p.2 ≤ v then μ p.2 else 0)

lemma Ħ (u v m : ℕ) :
    |ó u v m| ≤ log m := by
  calc |ó u v m|
      ≤ ∑ p ∈ β m, |(if p.1 ≤ u then Λ p.1 else 0) * (if p.2 ≤ v then μ p.2 else 0)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ β m, Λ p.1 * ζ p.2 := by
        refine Ξ fun p hp => ?_
        have a : |if p.1 ≤ u then Λ p.1 else 0| ≤ Λ p.1 := by
          by_cases h : p.1 ≤ u <;> simp [h, ψ Ζ]
        have b : |if p.2 ≤ v then μ p.2 else 0| ≤ 1 := by
          by_cases h : p.2 ≤ v
          · rw [if_pos h]; rcases Κ p.2 with h0 | a' | b'
            · simp [h0]
            · simp [a']
            · simp [b']
          · simp [h]
        have c : ζ p.2 = 1 := by
          simp [Μ (η hp)]
        rw [abs_mul, c, mul_one]
        exact (σ a b (abs_nonneg _) Ζ).trans (by simp)
    _ = (Λ * ζ) m :=
        (θ (f := Λ) (g := ζ) (n := m)).symm
    _ = log m := by rw [Ù]; rfl

def ć (u v Y q : ℕ) (χ : D q) : ℂ :=
  ∑ m ∈ (Icc 1 Y).filter (fun m => u < m), ∑ n ∈ Icc 1 (Y / m),
    (ó u v m : ℂ) * χ ((m * n : ℕ) : Z q)

def ý (u v X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖ć u v Y q χ‖
def ķ (u v X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u v X q χ
def ħ (X u Q : ℕ) : ℝ :=
  2 * (X : ℝ) + 2 * ((X : ℝ) * Q / √u) + 2 * ((u : ℝ) * √X * Q) + 2 * (√X * (Q : ℝ) ^ 2)

lemma Š (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ķ u u X Q ≤ 11520 * log X ^ 3 * ħ X u Q := by
  let a (m : ℕ) : ℂ := if u < m then (ó u u m : ℂ) else 0
  have i : ∀ Y q (χ : D q),
      ć u u Y q χ =
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * 1 * χ ((m * n : ℕ) : Z q) := by
    intro Y q χ; unfold ć; rw [ç]
    exact Θ rfl fun m _ => by by_cases h : u < m <;> simp [a, h]
  have c : ķ u u X Q = ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * 1 * χ ((m * n : ℕ) : Z q)‖) := by
    unfold ķ ý; simp_rw [i]
  rw [c]
  refine ţ a (fun _ => 1) X Q hX hQ (fun k => u < 2 * 2 ^ k ∧ 2 ^ k < u * u)
    (by simp [a]; omega) ?_ (fun _ _ _ => by simp) ?_ (ħ X u Q)
    (by unfold ħ; positivity) ?_
  · intro m _; dsimp [a]; by_cases h : u < m
    · rw [if_pos h, É, norm_eq_abs]; exact Ħ u u m
    · simp [h, ω]
  · intro k _ o m t s n _ _
    by_cases b : u < 2 * 2 ^ k
    · have r : ó u u m = 0 := by
        unfold ó; refine Ç fun p hp => ?_
        by_cases d : p.1 ≤ u ∧ p.2 ≤ u
        · exfalso; have := (γ.1 hp).1; have := Nat.mul_le_mul d.1 d.2; omega
        · by_cases b' : p.1 ≤ u <;> by_cases j' : p.2 ≤ u <;> simp_all
      simp [a, r]
    · simp [a, show ¬ u < m by omega]
  · intro k _ ⟨b, j⟩
    have e : ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) ≤ X := by exact_mod_cast (show 2 ^ k * (X / 2 ^ k) ≤ X by simpa [Ð] using Nat.div_mul_le_self X (2 ^ k))
    have f : ((2 ^ k : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 := by exact_mod_cast (show 2 ^ k ≤ u ^ 2 by simpa [pow_two] using j.le)
    have g : 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 ≤ 4 * ((u : ℝ) * √X * Q) ^ 2 := by
      have b' : ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 * X := by
        calc _ = ((2 ^ k : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ)) := by ring
          _ ≤ (u : ℝ) ^ 2 * X := σ f e (by positivity) (Ρ _)
      rw [mul_pow, mul_pow, à (by positivity)]
      nlinarith [ν b' (Ρ (Q : ℝ))]
    exact b6 (by positivity) (by exact_mod_cast (show 0 < u by omega)) (by positivity) (by positivity) (by positivity)
      e (by exact_mod_cast b.le) (by positivity) (by positivity) g le_rfl

def ġ (X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖ř Y (fun n => χ (n : Z q))‖

def bc (X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ġ X q χ

def Ĩ (X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ġ X q χ

lemma aw (Q : ℕ) (g : ∀ q, D q → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ q ∈ Icc 2 Q, ∀ χ ∈ ë q, g q χ ≤ C) :
    ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, g q χ ≤ (Q : ℝ) ^ 2 * C := by
  have a : ∀ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, g q χ ≤ (Q : ℝ) * C := by
    intro q hq
    have b : 0 < q := by have := (Ψ.1 hq).1; omega
    have : NeZero q := ⟨by omega⟩
    have c : (ë q).card ≤ (φ q) := by
      simpa only [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using
        card_le_univ (ë q)
    have d : (0 : ℝ) < (φ q) := by exact_mod_cast Nat.totient_pos.2 b
    calc _ ≤ ((q : ℝ) / (φ q)) * ∑ _chi ∈ ë q, C :=
          κ (Ξ fun χ hchi => hg q hq χ hchi) (by positivity)
      _ = ((q : ℝ) / (φ q)) * ((ë q).card * C) := by simp
      _ ≤ ((q : ℝ) / (φ q)) * ((φ q) * C) := by gcongr
      _ = (q : ℝ) * C := by field_simp
      _ ≤ (Q : ℝ) * C := ν (by exact_mod_cast (Ψ.1 hq).2) hC
  calc _ ≤ ∑ _q ∈ Icc 2 Q, (Q : ℝ) * C := Ξ a
    _ = ((Icc 2 Q).card : ℝ) * ((Q : ℝ) * C) := by simp
    _ ≤ (Q : ℝ) * ((Q : ℝ) * C) := ν (by exact_mod_cast (by simp : (Icc 2 Q).card ≤ Q)) (by positivity)
    _ = (Q : ℝ) ^ 2 * C := by ring

lemma Ŵ (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    Ĩ X Q ≤
      (4 * (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ)) +
      (2 * (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) +
        11520 * log X ^ 3 * ħ X u Q) +
      (11520 * log X ^ 3 * Ġ X u Q) +
      ((u : ℝ) * (Q : ℝ) ^ 2 * log ((u + 1 : ℕ) : ℝ)) := by
  let B1 : ℝ := 4 * (u : ℝ) * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ)
  let B2 : ℝ := 2 * (u : ℝ) * log u * √Q * log (2 * Q)
  let B4 : ℝ := (u : ℝ) * log ((u + 1 : ℕ) : ℝ)
  have x : 0 ≤ log (2 * (Q : ℝ)) := Ý (by exact_mod_cast (show 1 ≤ 2 * Q by omega))
  have ô : 0 ≤ B1 + B2 + B4 := by
    dsimp [B1, B2, B4]; have := ω (X + 1); have := ω u; have := ω (u + 1); positivity
  have í : ∀ q ∈ Icc 2 Q, ∀ χ ∈ ë q,
      ġ X q χ ≤
        (B1 + B2 + B4) + ý u u X q χ + Ć u u X q χ := by
    intro q hq χ hchi
    have s : 1 < q := by have := (Ψ.1 hq).1; omega
    have r : q ≤ Q := (Ψ.1 hq).2
    have c : χ.IsPrimitive := (Ω.1 hchi).2
    let g (n : ℕ) : ℂ := χ (n : Z q)
    have v : 2 * √q * log (2 * q) ≤ 2 * √Q * log (2 * Q) := by
      have := Υ (show (q : ℝ) ≤ Q by exact_mod_cast r)
      have := Γ (by positivity) (show 2 * (q : ℝ) ≤ 2 * Q by exact_mod_cast Nat.mul_le_mul_left 2 r)
      have := Ý (show (1 : ℝ) ≤ 2 * q by exact_mod_cast (show 1 ≤ 2 * q by omega))
      gcongr
    refine sup'_le _ _ fun Y hY => ?_
    have ð : Y ≤ X := Õ (υ.1 hY)
    let Fc := (Icc 1 Y).filter (fun m => m ≤ u)
    have a : (Fc.card : ℝ) ≤ u := by
      exact_mod_cast ((card_le_card fun m b => Ψ.2 ⟨(Ψ.1 (Ω.1 b).1).1, (Ω.1 b).2⟩).trans (by simp : (Icc 1 u).card ≤ u))
    have z : ř Y g = ľ u Y g - Ł u u Y g + Ĭ u u Y g + Ź u Y g := by
      unfold ř ľ Ł Ĭ Ź Ċ
      simp_rw [← sum_sub_distrib, ← È]
      refine Θ rfl fun n _ => ?_
      have h : Λ n = ģ u n - Ĥ u u n + ĥ u u n + Đ u n := by
        simpa [sub_eq_add_neg] using congrFun (congrArg DFunLike.coe (ap u u)) n
      rw [h]; push_cast; ring
    have ú : ‖ľ u Y g‖ ≤ B1 := by
      have i : ľ u Y g = ∑ m ∈ Fc, (μ m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), (log n : ℂ) * g n := by
        unfold ľ Ċ; simp_rw [b3, Ê, Ë, Å]
        have d : ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, ((if p.1 ≤ u then μ p.1 else 0 : ℝ) : ℂ) * (log p.2 : ℂ) * g k =
            ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, ((if p.1 ≤ u then μ p.1 else 0 : ℝ) : ℂ) * (log p.2 : ℂ) * g (p.1 * p.2) :=
          Θ rfl fun k _ => Θ rfl fun p hp => by rw [(γ.1 hp).1]
        rw [d, č (fun m n => ((if m ≤ u then μ m else 0 : ℝ) : ℂ) * (log n : ℂ) * g (m * n)) Y,
          ç]
        refine Θ rfl fun m _ => ?_
        by_cases b : m ≤ u
        · simp only [b, ↓reduceIte, Ä]; refine Θ rfl fun n _ => ?_; dsimp only [g]; rw [Ó, map_mul]; ring
        · simp [b]
      rw [i]
      calc _ ≤ ∑ m ∈ Fc, ‖(μ m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), (log n : ℂ) * g n‖ := ς _ _
        _ ≤ ∑ _m ∈ Fc, (4 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ)) := Ξ fun m _ => by
          rw [Ã, Ã]
          have ì : ‖(μ m : ℂ)‖ ≤ 1 := by rcases Κ m with h0 | h0 | h0 <;> simp [h0]
          have o : ‖∑ n ∈ Icc 1 (Y / m), (log n : ℂ) * g n‖ ≤ 4 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) := by
            have := ar s c ((Nat.div_le_self Y m).trans ð)
            have := ω (X + 1)
            calc _ ≤ 2 * (2 * √q * log (2 * q)) * log ((X + 1 : ℕ) : ℝ) := by dsimp only [g]; linarith
              _ ≤ 2 * (2 * √Q * log (2 * Q)) * log ((X + 1 : ℕ) : ℝ) := by gcongr
              _ = _ := by ring
          have ñ : ‖(μ m : ℂ)‖ * ‖g m‖ ≤ 1 :=
            (σ ì (Ν χ _) (Ο _) zero_le_one).trans (by norm_num)
          exact (σ ñ o (Ο _) zero_le_one).trans (by linarith)
        _ ≤ B1 := by
          simp only [sum_const, ê]
          exact (ν a (by have := ω (X + 1); positivity)).trans_eq (by dsimp [B1]; ring)
    have ù : ‖Ł u u Y g‖ ≤ B2 + ý u u X q χ := by
      have i : Ł u u Y g = (∑ m ∈ Fc, (ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n) + ć u u Y q χ := by
        unfold Ł Ċ; simp_rw [b4, Ê, Ë, Å]
        have d : ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal,
            ((∑ f ∈ p.1.divisorsAntidiagonal, (if f.1 ≤ u then Λ f.1 else 0) * (if f.2 ≤ u then μ f.2 else 0) : ℝ) : ℂ) *
              (ζ p.2 : ℂ) * g k =
            ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, (ó u u p.1 : ℂ) * g (p.1 * p.2) :=
          Θ rfl fun k _ => Θ rfl fun p hp => by
            have õ : ζ p.2 = 1 := by simp [Μ (η hp)]
            rw [(γ.1 hp).1, õ]; simp [ó]
        rw [d, č (fun m n => (ó u u m : ℂ) * g (m * n)) Y,
          ← sum_filter_add_sum_filter_not (Icc 1 Y) (fun m => m ≤ u)]
        congr 1
        · refine Θ rfl fun m _ => ?_; rw [Ä]; refine Θ rfl fun n _ => ?_; dsimp [g]; rw [Ó, map_mul]; ring
        · unfold ć; congr 1; ext m; simp only [Ω, not_le]
      rw [i]
      have î : ‖∑ m ∈ Fc, (ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n‖ ≤ B2 := by
        calc _ ≤ ∑ m ∈ Fc, ‖(ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n‖ := ς _ _
          _ ≤ ∑ _m ∈ Fc, (log u * (2 * √Q * log (2 * Q))) := Ξ fun m b => by
            rw [Ã, Ã]
            have ö : ‖(ó u u m : ℂ)‖ ≤ log u := by
              rw [É, norm_eq_abs]
              exact (Ħ u u m).trans (Γ (by exact_mod_cast (Ψ.1 (Ω.1 b).1).1) (by exact_mod_cast (Ω.1 b).2))
            have w : ‖∑ n ∈ Icc 1 (Y / m), g n‖ ≤ 2 * √Q * log (2 * Q) := (a0 s c (Y / m)).trans v
            exact (σ (σ ö (Ν χ _) (Ο _) (ω u)) w (Ο _) (by have := ω u; positivity)).trans_eq (by ring)
          _ ≤ B2 := by
            simp only [sum_const, ê]
            exact (ν a (by have := ω u; positivity)).trans_eq (by dsimp [B2]; ring)
      exact (ä _ _).trans (add_le_add î (ã (f := fun y => ‖ć u u y q χ‖) hY))
    have ø : ‖Ĭ u u Y g‖ ≤ Ć u u X q χ :=
      ã (f := fun y => ‖Ĭ u u y g‖) hY
    have ü : ‖Ź u Y g‖ ≤ B4 := by
      unfold Ź Ċ
      calc _ ≤ ∑ n ∈ Icc 1 Y, ‖(Đ u n : ℂ) * g n‖ := ς _ _
        _ = ∑ n ∈ Fc, ‖(Λ n : ℂ) * g n‖ := by
          rw [ç]; refine Θ rfl fun n _ => ?_
          change ‖((if n ≤ u then Λ n else 0 : ℝ) : ℂ) * _‖ = _; by_cases h : n ≤ u <;> simp [h]
        _ ≤ ∑ _n ∈ Fc, log ((u + 1 : ℕ) : ℝ) := Ξ fun n hn => by
          rw [Ã, É, norm_eq_abs, ψ Ζ]
          have d : Λ n ≤ log ((u + 1 : ℕ) : ℝ) :=
            Η.trans (Γ (by exact_mod_cast (Ψ.1 (Ω.1 hn).1).1) (by exact_mod_cast Nat.le_succ_of_le (Ω.1 hn).2))
          exact (σ d (Ν χ _) (Ο _) (ω _)).trans (by simp)
        _ ≤ B4 := by simp only [sum_const, ê]; exact ν a (ω _)
    rw [z]
    have := ä (ľ u Y g - Ł u u Y g + Ĭ u u Y g) (Ź u Y g)
    have := ä (ľ u Y g - Ł u u Y g) (Ĭ u u Y g)
    have := norm_sub_le (ľ u Y g) (Ł u u Y g)
    linarith
  have ò := aw Q (fun _ _ => B1 + B2 + B4) (B1 + B2 + B4) ô (fun _ _ _ _ => le_refl _)
  have e : Icc 2 Q ⊆ Icc 1 Q := fun q hq => Ψ.2 ⟨by have := (Ψ.1 hq).1; omega, (Ψ.1 hq).2⟩
  have t : ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u u X q χ ≤ ķ u u X Q :=
    Φ e fun q _ _ => τ (by positivity) (Æ fun χ _ =>
      (Ο _).trans (ã (f := fun y => ‖ć u u y q χ‖) (υ.2 (Nat.succ_pos X))))
  have j : ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u u X q χ ≤ ń u u X Q :=
    Φ e fun q _ _ => τ (by positivity) (Æ fun χ _ =>
      (Ο _).trans (ã (f := fun y => ‖Ĭ u u y (fun n => χ (n : Z q))‖) (υ.2 (Nat.succ_pos X))))
  have ï : Ĩ X Q ≤
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ _chi ∈ ë q, (B1 + B2 + B4)) +
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u u X q χ) +
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u u X q χ) := by
    unfold Ĩ
    calc _ ≤ ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
            ((B1 + B2 + B4) + ý u u X q χ + Ć u u X q χ) :=
          Ξ fun q hq => κ (Ξ fun χ hchi => í q hq χ hchi) (by positivity)
      _ = _ := by simp only [È, mul_add]
  have þ := t.trans (Š u X Q hu hX hQ)
  have û := j.trans (Ť u X Q hu hX hQ)
  have ÿ : (Q : ℝ) ^ 2 * (B1 + B2 + B4) =
      4 * (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) +
      2 * (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) +
      (u : ℝ) * (Q : ℝ) ^ 2 * log ((u + 1 : ℕ) : ℝ) := by dsimp [B1, B2, B4]; ring
  linarith

set_option maxHeartbeats 800000 in
lemma Ū (X Q : ℕ) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    Ĩ X Q ≤
      (400000 * log ((X : ℝ) * Q) ^ 3) *
        ((X : ℝ) + (X : ℝ) ^ (5 / 6 : ℝ) * Q + (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2) := by
  let L : ℝ := log ((X : ℝ) * Q)
  let S : ℝ := (X : ℝ) + (X : ℝ) ^ (5 / 6 : ℝ) * Q + (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2
  have Ā : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have o : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have a : (0 : ℝ) < X := by linarith
  have j : (0 : ℝ) < Q := by linarith
  have i : 0 ≤ S := by dsimp [S]; positivity
  have ö : (1 / 2 : ℝ) ≤ L := by
    have ú : (1 / 2 : ℝ) ≤ log 2 := by have := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
    exact ú.trans (Γ (by norm_num) (by nlinarith))
  have m : 0 ≤ L := by linarith
  have k : log X ≤ L := Γ a (by nlinarith)
  have p : log (2 * Q) ≤ L := Γ (by positivity) (by nlinarith)
  have e : log ((X + 1 : ℕ) : ℝ) ≤ 2 * L := by
    have ù : log 2 ≤ L := Γ (by norm_num) (by nlinarith)
    calc log ((X + 1 : ℕ) : ℝ) ≤ log (2 * X) := Γ (by positivity) (by push_cast; linarith)
      _ = log 2 + log X := Þ (by norm_num) a.ne'
      _ ≤ 2 * L := by linarith
  have d : √X = (X : ℝ) ^ (1 / 2 : ℝ) := ß X
  have t : (X : ℝ) ≤ S := by dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (5 / 6 : ℝ) * Q by positivity, show 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2 by positivity]
  have b : √X * (Q : ℝ) ^ 2 ≤ S := by rw [d]; dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (5 / 6 : ℝ) * Q by positivity]
  have c : (X : ℝ) ^ (5 / 6 : ℝ) * Q ≤ S := by dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2 by positivity]
  have ì : L ^ 2 ≤ 2 * L ^ 3 := by nlinarith [Ρ L]
  by_cases ă : X ≤ Q ^ 2
  · have ę : (X : ℝ) ≤ (Q : ℝ) ^ 2 := by exact_mod_cast ă
    have s := ğ X 1 X Q (fun _ => 1) (fun n => (Λ n : ℂ)) hX hQ
    rw [û, û] at s
    have ø : ą (fun _ => (1 : ℂ)) 1 = 1 := by simp [ą]
    have ó : ą (fun n => (Λ n : ℂ)) X ≤ X * log X ^ 2 := by
      calc ∑ n ∈ Icc 1 X, ‖(Λ n : ℂ)‖ ^ 2 ≤ ∑ _n ∈ Icc 1 X, log X ^ 2 := Ξ fun n hn => by
            have ú : ‖(Λ n : ℂ)‖ ≤ log X := by
              rw [É, norm_eq_abs, ψ Ζ]
              exact Η.trans (Γ (by exact_mod_cast (Ψ.1 hn).1) (by exact_mod_cast (Ψ.1 hn).2))
            nlinarith [Ο (Λ n : ℂ)]
        _ = _ := by simp
    have Č : ∑ q' ∈ Icc 1 Q, ((q' : ℝ) / q'.totient) * ∑ χ ∈ ë q',
        Ė (fun _ => 1) (fun n => (Λ n : ℂ)) 1 X X χ = bc X Q :=
      Θ rfl fun q' _ => congrArg _ (Θ rfl fun χ _ =>
        sup'_congr (H := by simp) rfl fun Y hY => congrArg norm (by
          have Ě := Õ (υ.1 hY)
          simp only [ð, ř, one_mul, Icc_self, sum_singleton]
          rw [← ç]; congr 1; ext n; simp only [Ω, Ψ]; omega))
    rw [Č, ø, Nat.cast_one, mul_one] at s
    have ú : √(36 * (1 + (Q : ℝ) ^ 2)) ≤ 9 * Q := sqrt_le_iff.2 ⟨by positivity, by nlinarith [Ρ ((Q : ℝ) - 1)]⟩
    have ù : √(36 * ((X : ℝ) + (Q : ℝ) ^ 2) * ą (fun n => (Λ n : ℂ)) X) ≤ 9 * Q * √X * log X := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc _ ≤ 36 * (2 * (Q : ℝ) ^ 2) * ((X : ℝ) * log X ^ 2) := σ (by linarith) ó (by unfold ą; positivity) (by positivity)
        _ ≤ 81 * (Q : ℝ) ^ 2 * X * log X ^ 2 := by nlinarith [τ (Ρ (Q : ℝ)) (τ a.le (Ρ (log X)))]
        _ = _ := by rw [mul_pow, mul_pow, mul_pow, à a.le]; ring
    have Ĉ : 16 + 4 * log ((X : ℝ) + 1) ≤ 40 * L := by have : log ((X : ℝ) + 1) ≤ 2 * L := (by simpa [Nat.cast_add, Nat.cast_one] using e); linarith
    have ü : √(36 * (1 + (Q : ℝ) ^ 2)) * √(36 * ((X : ℝ) + (Q : ℝ) ^ 2) * ą (fun n => (Λ n : ℂ)) X) ≤ 81 * S * L := by
      calc _ ≤ (9 * Q) * (9 * Q * √X * log X) := σ ú ù (Τ _) (by positivity)
        _ = 81 * (√X * (Q : ℝ) ^ 2) * log X := by ring
        _ ≤ _ := by nlinarith [σ b k (ω X) i]
    have ď : Ĩ X Q ≤ bc X Q :=
      Φ (fun q hq => Ψ.2 ⟨by have := (Ψ.1 hq).1; omega, (Ψ.1 hq).2⟩)
        (fun q _ _ => τ (by positivity) (Æ fun χ _ =>
          (Ο _).trans (ã (f := fun y => ‖ř y (fun n => χ (n : Z q))‖) (υ.2 (Nat.succ_pos X)))))
    calc Ĩ X Q ≤ (40 * L) * (81 * S * L) := ď.trans (s.trans (σ Ĉ ü (by positivity) (by positivity)))
      _ = 3240 * S * L ^ 2 := by ring
      _ ≤ 3240 * S * (2 * L ^ 3) := κ ì (by positivity)
      _ ≤ _ := by nlinarith [τ i (å m 3)]
  have g : ∀ r : ℝ, 1 ≤ r → r ≤ X →
      r * (Q : ℝ) ^ 2 * √Q ≤ S → (X : ℝ) * Q / √r ≤ 2 * S → r * √X * Q ≤ S →
      Ĩ X Q ≤ (400000 * L ^ 3) * S := by
    intro r ô Ċ ċ Ď ĉ
    let u : ℕ := Nat.ceil r
    have ā : 0 < r := by linarith only [ô]
    have w : r ≤ u := Nat.le_ceil r
    have ï : (u : ℝ) ≤ 2 * r := by have := Nat.ceil_lt_add_one ā.le; linarith only [this, ô]
    have Ē : 1 ≤ u := Ô.2 fun h => by have : (u : ℝ) = 0 := (by simp [h]); linarith only [this, ô, w]
    have ÿ : u ≤ X := Nat.ceil_le.2 Ċ
    have Ă : (u : ℝ) * (Q : ℝ) ^ 2 * √Q ≤ 2 * S :=
      (ν (ν ï (Ρ _)) (Τ _)).trans (by linarith only [ċ])
    have č : (X : ℝ) * Q / √u ≤ 2 * S :=
      (div_le_div_of_nonneg_left (by positivity) (sqrt_pos.2 ā) (Υ w)).trans Ď
    have Ę : (u : ℝ) * √X * Q ≤ 2 * S :=
      (ν (ν ï (Τ _)) j.le).trans (by linarith only [ĉ])
    have ñ := Ŵ u X Q Ē hX hQ
    dsimp [ħ, Ġ] at ñ
    have ý : log u ≤ L := (Γ (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast ÿ)).trans k
    have z : log ((u + 1 : ℕ) : ℝ) ≤ 2 * L := (Γ (by positivity) (by exact_mod_cast Nat.add_le_add_right ÿ 1)).trans e
    have õ : (u : ℝ) * (Q : ℝ) ^ 2 ≤ 2 * S :=
      le_trans (by simpa using κ (by simpa using Υ o : (1 : ℝ) ≤ √Q) (by positivity : (0 : ℝ) ≤ (u : ℝ) * (Q : ℝ) ^ 2)) Ă
    have v : S * L ^ 2 ≤ 2 * (S * L ^ 3) := by have := κ ì i; linarith only [this]
    have þ : S * L ≤ 4 * (S * L ^ 3) := by have := κ (show L ≤ 4 * L ^ 3 by nlinarith only [ö, Ρ L]) i; linarith only [this]
    have ù : (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) ≤ 8 * (S * L ^ 3) := by
      have ć : log (2 * Q) * log ((X + 1 : ℕ) : ℝ) ≤ 2 * L ^ 2 := by
        have := σ p e (ω (X + 1)) m; linarith only [this, show L * (2 * L) = 2 * L ^ 2 by ring]
      have î := σ Ă ć (τ (Ý (by linarith only [o])) (ω (X + 1))) (by positivity)
      linarith only [î, show (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) = ((u : ℝ) * (Q : ℝ) ^ 2 * √Q) * (log (2 * Q) * log ((X + 1 : ℕ) : ℝ)) by ring, v]
    have ē : (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) ≤ 4 * (S * L ^ 3) := by
      have ć : log u * log (2 * Q) ≤ L ^ 2 := by simpa [sq] using σ ý p (Ý (by linarith only [o])) m
      have î := σ Ă ć (τ (ω u) (Ý (by linarith only [o]))) (by positivity)
      linarith only [î, show (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) = (u : ℝ) * (Q : ℝ) ^ 2 * √Q * (log u * log (2 * Q)) by ring, v]
    have Đ : log X ^ 3 ≤ L ^ 3 := Α (ω X) k 3
    have ė : (u : ℝ) * (Q : ℝ) ^ 2 * log ((u + 1 : ℕ) : ℝ) ≤ 16 * (S * L ^ 3) := by
      have î := σ õ z (ω (u + 1)) (by positivity); linarith only [î, þ]
    have ø := σ Đ (show 2 * (X : ℝ) + 2 * ((X : ℝ) * Q / √u) + 2 * ((u : ℝ) * √X * Q) + 2 * (√X * (Q : ℝ) ^ 2) ≤ 12 * S by linarith only [t, č, Ę, b]) (by positivity) (å m 3)
    have ó := σ Đ (show 2 * (X : ℝ) + 4 * ((X : ℝ) * Q / √u) + 2 * (√X * (Q : ℝ) ^ 2) ≤ 12 * S by linarith only [t, č, b]) (by positivity) (å m 3)
    linarith only [ñ, ù, ē, ė, ø, ó, show 0 ≤ S * L ^ 3 by positivity]
  have ò : (Q : ℝ) ^ 2 ≤ X := by exact_mod_cast (show Q ^ 2 ≤ X by omega)
  by_cases Ą : Q ^ 3 ≤ X
  · have Ć : (Q : ℝ) ^ 3 ≤ X := by exact_mod_cast Ą
    let r : ℝ := (X : ℝ) ^ (1 / 3 : ℝ)
    have đ : (Q : ℝ) ≤ r := by
      have : (Q : ℝ) ^ (3 : ℝ) ≤ X := by simpa [rpow_natCast] using Ć
      calc (Q : ℝ) = ((Q : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by rw [← á j.le]; norm_num
        _ ≤ r := rpow_le_rpow (by positivity) this (by norm_num)
    refine g r (one_le_rpow (by linarith only [Ā]) (by norm_num))
      ((rpow_le_rpow_of_exponent_le (by linarith only [Ā]) (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (rpow_one X)) ?_ ?_ ?_
    · calc r * (Q : ℝ) ^ 2 * √Q ≤ r * (Q : ℝ) ^ 2 * √r := κ (Υ đ) (by positivity)
        _ = (r * √r) * (Q : ℝ) ^ 2 := by ring
        _ = √X * (Q : ℝ) ^ 2 := by rw [d, ß]; dsimp [r]; rw [← á a.le, ← rpow_add a]; norm_num
        _ ≤ S := b
    · calc (X : ℝ) * Q / √r = ((X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (1 / 6 : ℝ)) * Q := by
            rw [ß]; dsimp [r]; rw [← á a.le, rpow_one]; norm_num; ring
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [← rpow_sub a]; norm_num
        _ ≤ 2 * S := by linarith only [c, i]
    · calc r * √X * Q = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [d]; dsimp [r]; rw [← rpow_add a]; norm_num
        _ ≤ S := c
  · have í : (X : ℝ) ≤ (Q : ℝ) ^ (3 : ℝ) := by simpa [rpow_natCast] using (show (X : ℝ) ≤ (Q : ℝ) ^ 3 by exact_mod_cast (show X ≤ Q ^ 3 by omega))
    have ĕ : (X : ℝ) ^ (1 / 6 : ℝ) ≤ √Q := by
      rw [ß]; exact (rpow_le_rpow a.le í (by norm_num)).trans_eq (by rw [← á j.le]; norm_num)
    have Ĕ : (X : ℝ) ^ (2 / 3 : ℝ) ≤ (Q : ℝ) ^ 2 :=
      (rpow_le_rpow a.le í (by norm_num)).trans_eq (by rw [← á j.le]; norm_num)
    refine g ((X : ℝ) / (Q : ℝ) ^ 2) ((one_le_div (by positivity)).2 ò) (div_le_self a.le (by nlinarith only [o])) ?_ ?_ ?_
    · calc (X : ℝ) / (Q : ℝ) ^ 2 * (Q : ℝ) ^ 2 * √Q = (X : ℝ) * √Q := by field_simp
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ) * √Q := by rw [← rpow_add a]; norm_num
        _ ≤ (X : ℝ) ^ (5 / 6 : ℝ) * √Q * √Q := by gcongr
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [mul_assoc, é j.le]
        _ ≤ S := c
    · calc (X : ℝ) * Q / √((X : ℝ) / (Q : ℝ) ^ 2) = (X : ℝ) * Q / (√X / Q) := by rw [sqrt_div a.le, sqrt_sq j.le]
        _ = √X * (Q : ℝ) ^ 2 := by have : √X ≠ 0 := (sqrt_pos.2 a).ne'; field_simp; rw [à a.le]
        _ ≤ 2 * S := by linarith only [b, i]
    · calc (X : ℝ) / (Q : ℝ) ^ 2 * √X * Q = (X : ℝ) ^ (5 / 6 : ℝ) * (X : ℝ) ^ (2 / 3 : ℝ) / Q := by
            rw [d, ← rpow_add a, show (5 / 6 + 2 / 3 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add_one a.ne']; field_simp
        _ ≤ (X : ℝ) ^ (5 / 6 : ℝ) * (Q : ℝ) ^ 2 / Q := by gcongr
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by field_simp
        _ ≤ S := c
end
end V

open scoped Classical in
theorem OMA_LS8_H2.sol :
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0:ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Finset.Icc 1 k, (d:ℝ) * P x d ≤ (C * Real.log ((x:ℝ)*k)^3) *
      (x + (x:ℝ)^(5/6:ℝ)*k + (x:ℝ)^(1/2:ℝ)*(k:ℝ)^2) := by
  refine ⟨400000, by norm_num, fun x k hx hk => ?_⟩
  refine le_trans ?_ (V.Ū x k hx hk)
  dsimp only
  have h1 : ∀ χ : DirichletCharacter ℂ 1, χ = 1 := fun χ => by ext a; simp [Subsingleton.elim a 1]
  rw [← Finset.insert_Icc_succ_left_eq_Icc hk, Finset.sum_insert (by simp)]
  unfold V.Ĩ
  change _ + ∑ d ∈ Finset.Icc 2 k, _ ≤ _
  refine (add_le_add ?_ (Finset.sum_le_sum fun d _ => ?_)).trans (by rw [zero_add])
  · exact le_of_eq (mul_eq_zero_of_right _ (div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun χ hχ => absurd (h1 χ) (by simp only [Finset.mem_erase] at hχ; exact hχ.1)))))
  · rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun χ hχ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_of_mem_erase hχ)).2⟩)
      fun χ _ _ => (norm_nonneg _).trans (Finset.le_sup' (f := fun y => ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖) (Finset.mem_range.2 (Nat.succ_pos x)))) (by positivity)

end

end T5Kit


/-!
# erdos-122, τ half: piece H3 (design-averaged primes in progressions) FROM T4 + T5 (wE14, 11 Dec 2026)

Local build file. Proves `WE14Tau.h3_of : T4 → T5 → H3_BVavg` (statements copied verbatim from
.oma/scratch/wE14/interface.lean). T4/T5 are the merged wiki inputs (Bombieri–Vinogradov tree,
kit adapted from Jonas Whidden, Apache-2.0); here they are hypotheses. Chebyshev inputs from Mathlib.
-/

namespace WE14Tau

open Finset Real Filter ArithmeticFunction
open scoped Classical

/-- T5 (verbatim the merged H2 of reductions/ElliottHalberstamConjecture.elliott_halberstam.variants.
bombieri_vinogradov.R1.H1.R1.H2.R1.lean): the Vaughan / large-sieve mean value
`∑_{d ≤ k} d · P(x, d) ≤ C (log xk)^3 (x + x^{5/6} k + x^{1/2} k^2)`. -/
def T5 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0:ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Icc 1 k, (d:ℝ) * P x d ≤ (C * Real.log ((x:ℝ)*k)^3) *
      (x + (x:ℝ)^(5/6:ℝ)*k + (x:ℝ)^(1/2:ℝ)*(k:ℝ)^2)

/-- T4 (single modulus): orthogonality + reduction to primitive characters,
`|ψ(y; N, a) − ψ(y)/φ(N)| ≤ (1/φ(N)) ∑_{d ∣ N} ∑*_{χ mod d, χ ≠ 1} max_{y' ≤ X} |ψ(y', χ)| + log N log X / log 2`.
Content of `BombieriVinogradov.WeightedBombieriVinogradov.abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive`
(merged, proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H1.lean). -/
def T4 : Prop :=
  ∀ X N a y : ℕ, 2 ≤ X → 0 < N → Nat.Coprime a N → y ≤ X →
    |∑ n ∈ Icc 1 y, (if (n : ZMod N) = (a : ZMod N) then (Λ n : ℝ) else 0)
        - (∑ n ∈ Icc 1 y, (Λ n : ℝ)) / N.totient| ≤
      (∑ d ∈ N.divisors, ∑ χ ∈ ((Finset.univ.filter
        (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
          (Finset.range (X+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
            (Λ n : ℂ) * χ (n : ZMod d)‖)) / N.totient
        + Real.log N * Real.log X / Real.log 2

/-- **H3 (design-averaged primes in progressions).** For any finite family `i ↦ (D i, b i, X i)` of moduli,
coprime residues and lengths, weighted by `0 ≤ w i ≤ wmax`, in which every `d > 1` divides at most a fraction
`η` of the moduli: the weighted defect of the prime counts `#{p ∈ (X, 5X] : p ≡ b (mod D)}` against
`X / (φ(D) log 5X)` is small. Proof plan: per member, T4 + Chebyshev (θ(5X) − θ(X) ≥ X, ψ − θ ≤ 2√y log y);
sum over members, swap with the divisor sum, use the η-bound, then T5 at `x = 5 Xmax`, `k = Dmax`. -/
def H3_BVavg : Prop :=
  ∃ C > (0:ℝ), ∃ X0 : ℕ, ∀ (ι : Type) [Fintype ι] (D b X : ι → ℕ) (w : ι → ℝ)
    (Dmax Xmax : ℕ) (η wmax : ℝ),
    (∀ i, 0 < D i ∧ D i ≤ Dmax) → (∀ i, Nat.Coprime (b i) (D i)) →
    (∀ i, X0 ≤ X i ∧ X i ≤ Xmax) → (∀ i, 0 ≤ w i ∧ w i ≤ wmax) → Dmax ^ 6 ≤ Xmax →
    (∀ d : ℕ, 1 < d →
      ((Finset.univ.filter (fun i => d ∣ D i)).card : ℝ) ≤ η * Fintype.card ι) →
    ∑ i, w i * (X i : ℝ) - ∑ i, w i * ((D i).totient : ℝ) *
        (((Finset.Ioc (X i) (5 * X i)).filter
          (fun p => p.Prime ∧ p ≡ b i [MOD D i])).card : ℝ) * Real.log (5 * X i) ≤
      C * wmax * Fintype.card ι *
        (η * Real.log Xmax ^ 3 * Xmax + Dmax * Real.sqrt Xmax * Real.log Xmax)

/-! ## Proof of H3 from T4 and T5 -/

/-- the nonprincipal primitive maximal sum `∑*_{χ mod d, χ ≠ 1} max_{y ≤ X} |ψ(y, χ)|`. -/
noncomputable def npms (X d : ℕ) : ℝ :=
  ∑ χ ∈ ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
    (Finset.range (X+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖)

lemma npms_nonneg (X d : ℕ) : 0 ≤ npms X d := by
  unfold npms
  apply Finset.sum_nonneg
  intro χ _
  exact le_trans (norm_nonneg _) (Finset.le_sup'
    (fun y => ‖∑ n ∈ Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖) (Finset.mem_range.mpr (Nat.succ_pos X)))

lemma npms_mono {X X' : ℕ} (h : X ≤ X') (d : ℕ) : npms X d ≤ npms X' d := by
  unfold npms
  apply Finset.sum_le_sum
  intro χ _
  apply Finset.sup'_le
  intro y hy
  have hy' : y ∈ Finset.range (X' + 1) := by
    rw [Finset.mem_range] at hy ⊢; omega
  exact Finset.le_sup'_of_le _ hy' le_rfl

lemma npms_one (X : ℕ) : npms X 1 = 0 := by
  unfold npms
  have h1 : ∀ χ : DirichletCharacter ℂ 1, χ = 1 := fun χ => by
    ext a; simp [Subsingleton.elim a 1]
  apply Finset.sum_eq_zero
  intro χ hχ
  exact absurd (h1 χ)
    ((@Finset.mem_erase _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp hχ).1

lemma icc_one_eq_ioc (y : ℕ) : Finset.Icc 1 y = Finset.Ioc 0 y := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

lemma psi_nat (y : ℕ) : Chebyshev.psi (y : ℝ) = ∑ n ∈ Icc 1 y, (Λ n : ℝ) := by
  rw [Chebyshev.psi, Nat.floor_natCast, icc_one_eq_ioc]

/-- `√x · log x ≤ x / 100` for all large `x`. -/
lemma ev_sqrt_log : ∀ᶠ x : ℝ in atTop, Real.sqrt x * Real.log x ≤ x / 100 := by
  have e1 := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).def
    (by norm_num : (0:ℝ) < 1/100)
  filter_upwards [e1, eventually_ge_atTop (1:ℝ)] with x hx h1
  have hx0 : 0 ≤ x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg h1
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),
    ← Real.sqrt_eq_rpow] at hx
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  calc Real.sqrt x * Real.log x ≤ Real.sqrt x * (1/100 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hx hs
    _ = x / 100 := by rw [show Real.sqrt x * (1/100 * Real.sqrt x) = (Real.sqrt x * Real.sqrt x) / 100 by ring,
          Real.mul_self_sqrt hx0]

/-- Chebyshev: `ψ(5X) − ψ(X) ≥ X` for all large `X` (Mathlib bounds `theta_ge`, `psi_le`). -/
lemma cheb_gap : ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
    (X : ℝ) ≤ Chebyshev.psi ((5 * X : ℕ) : ℝ) - Chebyshev.psi (X : ℝ) := by
  have hN : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN5 : Tendsto (fun X : ℕ => 5 * (X : ℝ)) atTop atTop :=
    hN.const_mul_atTop (by norm_num)
  have hN51 : Tendsto (fun X : ℕ => 5 * (X : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 hN5
  have e2 := (isLittleO_log_id_atTop).def (by norm_num : (0:ℝ) < 1/100)
  have E : ∀ᶠ X : ℕ in atTop, (1 ≤ X) ∧
      (Real.sqrt (X:ℝ) * Real.log X ≤ (X:ℝ) / 100) ∧
      (Real.sqrt (5 * (X:ℝ)) * Real.log (5 * (X:ℝ)) ≤ 5 * (X:ℝ) / 100) ∧
      (‖Real.log (5 * (X:ℝ) + 1)‖ ≤ 1/100 * ‖id (5 * (X:ℝ) + 1)‖) :=
    (eventually_ge_atTop 1).and ((hN.eventually ev_sqrt_log).and
      ((hN5.eventually ev_sqrt_log).and (hN51.eventually e2)))
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp E
  refine ⟨X0, fun X hX => ?_⟩
  obtain ⟨h1, hA, hB, hC⟩ := hX0 X hX
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast h1
  have hl51 : 0 ≤ Real.log (5 * (X:ℝ) + 1) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hl51, id, Real.norm_of_nonneg (by linarith)] at hC
  have ht := Chebyshev.theta_ge (5 * X)
  have hp := Chebyshev.psi_le hX1
  have htp := Chebyshev.theta_le_psi ((5 * X : ℕ) : ℝ)
  push_cast at ht htp ⊢
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_gt_d9
  have hXl : 0.6931471803 * (X:ℝ) ≤ Real.log 2 * X := by nlinarith
  rw [hlog4] at hp
  have hsq5 : Real.sqrt (5 * (X:ℝ)) = √(5 * (X:ℝ)) := rfl
  nlinarith [hA, hB, hC, ht, hp, htp, hXl]

/-- per-member bound: T4 at level `5X` plus Chebyshev. -/
lemma member_bound (t4 : T4) (X0 : ℕ)
    (hX0 : ∀ X : ℕ, X0 ≤ X → (X : ℝ) ≤ Chebyshev.psi ((5 * X : ℕ) : ℝ) - Chebyshev.psi (X : ℝ))
    (D b X : ℕ) (hD : 0 < D) (hb : Nat.Coprime b D) (hX : X0 ≤ X) (hX1 : 1 ≤ X) :
    (X : ℝ) - (D.totient : ℝ) *
        (((Finset.Ioc X (5 * X)).filter (fun p => p.Prime ∧ p ≡ b [MOD D])).card : ℝ) *
        Real.log (5 * X) ≤
      2 * ∑ d ∈ D.divisors, npms (5 * X) d +
        2 * (D.totient : ℝ) * Real.log D * Real.log (5 * X) / Real.log 2 +
        (D.totient : ℝ) * (2 * Real.sqrt (5 * X) * Real.log (5 * X)) := by
  set y := 5 * X with hy
  have hyR : (y : ℝ) = 5 * (X : ℝ) := by rw [hy]; push_cast; ring
  have hXy : X ≤ y := by omega
  have hy2 : 2 ≤ y := by omega
  have hyR1 : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hφ : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  have hlogy : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg hyR1
  -- the progression sums
  let f : ℕ → ℝ := fun n => if (n : ZMod D) = (b : ZMod D) then (Λ n : ℝ) else 0
  have hS : ∑ n ∈ Icc 1 y, f n - ∑ n ∈ Icc 1 X, f n = ∑ n ∈ Ioc X y, f n := by
    rw [icc_one_eq_ioc, icc_one_eq_ioc, ← Finset.sum_Ioc_consecutive f (Nat.zero_le X) hXy]
    ring
  -- (2) the sum over (X, y] against primes and prime powers
  set N := ((Finset.Ioc X y).filter (fun p => p.Prime ∧ p ≡ b [MOD D])).card with hNdef
  have hterm : ∀ n ∈ Ioc X y, f n ≤ (if n.Prime ∧ n ≡ b [MOD D] then Real.log y else 0) +
      (if ¬ n.Prime then (Λ n : ℝ) else 0) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    simp only [f]
    by_cases hp : n.Prime
    · rw [vonMangoldt_apply_prime hp]
      by_cases hc : (n : ZMod D) = (b : ZMod D)
      · have hm : n ≡ b [MOD D] := (ZMod.natCast_eq_natCast_iff' n b D).mp hc
        rw [if_pos hc, if_pos ⟨hp, hm⟩, if_neg (not_not.mpr hp), add_zero]
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hn.2)
      · rw [if_neg hc, if_neg (not_not.mpr hp), add_zero]
        split_ifs <;> linarith
    · rw [if_neg (show ¬ (n.Prime ∧ n ≡ b [MOD D]) from fun h => hp h.1), if_pos hp, zero_add]
      split_ifs <;> first | exact le_rfl | exact vonMangoldt_nonneg
  have hsum1 : ∑ n ∈ Ioc X y, (if n.Prime ∧ n ≡ b [MOD D] then Real.log y else 0) =
      (N : ℝ) * Real.log y := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ n ∈ Ioc X y, (if ¬ n.Prime then (Λ n : ℝ) else 0) ≤
      2 * Real.sqrt y * Real.log y := by
    calc ∑ n ∈ Ioc X y, (if ¬ n.Prime then (Λ n : ℝ) else 0)
        ≤ ∑ n ∈ Ioc 0 y, (if ¬ n.Prime then (Λ n : ℝ) else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn; rw [Finset.mem_Ioc] at hn ⊢; omega
          · intro n _ _
            split_ifs <;> first | exact le_rfl | exact vonMangoldt_nonneg
      _ = Chebyshev.psi y - Chebyshev.theta y := by
          rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
      _ ≤ 2 * Real.sqrt y * Real.log y := Chebyshev.psi_sub_theta_le hyR1
  have hS2 : ∑ n ∈ Ioc X y, f n ≤ (N : ℝ) * Real.log y + 2 * Real.sqrt y * Real.log y := by
    calc ∑ n ∈ Ioc X y, f n ≤ ∑ n ∈ Ioc X y, ((if n.Prime ∧ n ≡ b [MOD D] then Real.log y else 0) +
          (if ¬ n.Prime then (Λ n : ℝ) else 0)) := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_add_distrib, hsum1]
      _ ≤ _ := by linarith [hsum2]
  -- (3) T4 at level y, for y and for X
  have hT4y := t4 y D b y hy2 hD hb le_rfl
  have hT4X := t4 y D b X hy2 hD hb hXy
  set B := (∑ d ∈ D.divisors, npms y d) / (D.totient : ℝ) + Real.log D * Real.log y / Real.log 2
    with hB
  have hB' : (∑ d ∈ D.divisors, ∑ χ ∈ ((Finset.univ.filter
        (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
          (Finset.range (y+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
            (Λ n : ℂ) * χ (n : ZMod d)‖)) / (D.totient : ℝ)
        + Real.log D * Real.log y / Real.log 2 = B := rfl
  rw [hB'] at hT4y hT4X
  have hpy := (abs_le.mp hT4y)
  have hpX := (abs_le.mp hT4X)
  -- (4) Chebyshev gap
  have hgap := hX0 X hX
  rw [show ((5 * X : ℕ) : ℝ) = (y : ℝ) by rw [hy], psi_nat, psi_nat] at hgap
  -- combine
  have hfy : ∑ n ∈ Icc 1 y, f n = ∑ n ∈ Icc 1 y,
      (if (n : ZMod D) = (b : ZMod D) then (Λ n : ℝ) else 0) := rfl
  have hfX : ∑ n ∈ Icc 1 X, f n = ∑ n ∈ Icc 1 X,
      (if (n : ZMod D) = (b : ZMod D) then (Λ n : ℝ) else 0) := rfl
  have hdiff : (X : ℝ) / D.totient - 2 * B ≤ ∑ n ∈ Ioc X y, f n := by
    rw [← hS, hfy, hfX]
    have : (X : ℝ) / D.totient ≤ (∑ n ∈ Icc 1 y, (Λ n : ℝ)) / D.totient -
        (∑ n ∈ Icc 1 X, (Λ n : ℝ)) / D.totient := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right hgap hφ.le
    linarith [hpy.1, hpX.2]
  have hmain : (X : ℝ) / D.totient - 2 * B - 2 * Real.sqrt y * Real.log y ≤ (N : ℝ) * Real.log y := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hmain hφ.le
  have hexp : (D.totient : ℝ) * ((X : ℝ) / D.totient - 2 * B - 2 * Real.sqrt y * Real.log y) =
      (X : ℝ) - 2 * ∑ d ∈ D.divisors, npms y d -
        2 * (D.totient : ℝ) * Real.log D * Real.log y / Real.log 2 -
        (D.totient : ℝ) * (2 * Real.sqrt y * Real.log y) := by
    rw [hB]; field_simp; ring
  rw [hexp] at hmul
  rw [← hyR]
  linarith [hmul]

/-- the sum over the divisors of `D ≤ Dmax`, written over `Icc 1 Dmax`. -/
lemma sum_divisors_eq_sum_Icc (f : ℕ → ℝ) {D Dmax : ℕ} (hD : 0 < D) (hDm : D ≤ Dmax) :
    ∑ d ∈ D.divisors, f d = ∑ d ∈ Icc 1 Dmax, if d ∣ D then f d else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hd, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hD, (Nat.le_of_dvd hD hd).trans hDm⟩, hd⟩
  · rintro ⟨-, hd⟩
    exact ⟨hd, hD.ne'⟩

set_option maxHeartbeats 1600000 in
/-- **H3 from T4 and T5.** -/
theorem h3_of (t4 : T4) (t5 : T5) : H3_BVavg := by
  obtain ⟨C5, hC5, h5⟩ := t5
  have h5' : ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
      ∑ d ∈ Icc 1 k, (d:ℝ) * (npms x d / (d.totient : ℝ)) ≤ (C5 * Real.log ((x:ℝ)*k)^3) *
        (x + (x:ℝ)^(5/6:ℝ)*k + (x:ℝ)^(1/2:ℝ)*(k:ℝ)^2) := h5
  obtain ⟨X0', hX0'⟩ := cheb_gap
  refine ⟨810 * C5 + 14, by positivity, max X0' 5, ?_⟩
  intro ι _ D b X w Dmax Xmax η wmax hD hb hX hw hDX hη
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hc | hc
  · have he : (Finset.univ : Finset ι) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (Fintype.card_eq_zero_iff.mp hc)
    simp [he, hc]
  obtain ⟨i0⟩ : Nonempty ι := Fintype.card_pos_iff.mp hc
  have hcR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hc
  have hη0 : 0 ≤ η := by
    have h2 := hη 2 (by norm_num)
    have : (0 : ℝ) ≤ η * Fintype.card ι := le_trans (Nat.cast_nonneg _) h2
    exact nonneg_of_mul_nonneg_left this hcR
  have hwmax : 0 ≤ wmax := (hw i0).1.trans (hw i0).2
  have hDmax1 : 1 ≤ Dmax := le_trans (Nat.succ_le_of_lt (hD i0).1) (hD i0).2
  have hXmax5 : 5 ≤ Xmax := le_trans (le_trans (le_max_right _ _) (hX i0).1) (hX i0).2
  have hDX' : Dmax ≤ Xmax := le_trans (Nat.le_self_pow (by norm_num) Dmax) hDX
  have hXmR : (5 : ℝ) ≤ Xmax := by exact_mod_cast hXmax5
  have hDmR : (1 : ℝ) ≤ Dmax := by exact_mod_cast hDmax1
  have hDXR : (Dmax : ℝ) ≤ Xmax := by exact_mod_cast hDX'
  have hDX6R : (Dmax : ℝ) ^ 6 ≤ Xmax := by exact_mod_cast hDX
  have hlogXm : 0 ≤ Real.log Xmax := Real.log_nonneg (by linarith)
  have hsqXm : 0 ≤ Real.sqrt Xmax := Real.sqrt_nonneg _
  -- uniform per-member bound
  let F : ℕ → ℝ := fun d => npms (5 * Xmax) d
  let Rmax : ℝ := 2 * (Dmax : ℝ) * Real.log Dmax * Real.log (5 * Xmax) / Real.log 2 +
    (Dmax : ℝ) * (2 * Real.sqrt (5 * Xmax) * Real.log (5 * Xmax))
  have hF0 : ∀ d, 0 ≤ F d := fun d => npms_nonneg _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hRmax0 : 0 ≤ Rmax := by
    have : 0 ≤ Real.log (Dmax : ℝ) := Real.log_nonneg hDmR
    have : 0 ≤ Real.log (5 * (Xmax : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hmem : ∀ i, (X i : ℝ) - ((D i).totient : ℝ) *
        (((Finset.Ioc (X i) (5 * X i)).filter (fun p => p.Prime ∧ p ≡ b i [MOD D i])).card : ℝ) *
        Real.log (5 * X i) ≤ 2 * ∑ d ∈ (D i).divisors, F d + Rmax := by
    intro i
    have hXi : X0' ≤ X i := le_trans (le_max_left _ _) (hX i).1
    have hXi1 : 1 ≤ X i := le_trans (by norm_num) (le_trans (le_max_right X0' 5) (hX i).1)
    have hmb := member_bound t4 X0' hX0' (D i) (b i) (X i) (hD i).1 (hb i) hXi hXi1
    refine hmb.trans ?_
    have hXiR : (1 : ℝ) ≤ X i := by exact_mod_cast hXi1
    have hXiXm : (X i : ℝ) ≤ Xmax := by exact_mod_cast (hX i).2
    have hDiR : (1 : ℝ) ≤ D i := by exact_mod_cast (hD i).1
    have hDiDm : (D i : ℝ) ≤ Dmax := by exact_mod_cast (hD i).2
    have hφi : ((D i).totient : ℝ) ≤ Dmax := by
      have := Nat.totient_le (D i); exact le_trans (by exact_mod_cast this) hDiDm
    have hφi0 : (0 : ℝ) ≤ (D i).totient := Nat.cast_nonneg _
    have hlD : Real.log (D i) ≤ Real.log Dmax := Real.log_le_log (by linarith) hDiDm
    have hlD0 : 0 ≤ Real.log (D i : ℝ) := Real.log_nonneg hDiR
    have hl5 : Real.log (5 * (X i : ℝ)) ≤ Real.log (5 * Xmax) :=
      Real.log_le_log (by linarith) (by linarith)
    have hl50 : 0 ≤ Real.log (5 * (X i : ℝ)) := Real.log_nonneg (by linarith)
    have hs5 : Real.sqrt (5 * (X i : ℝ)) ≤ Real.sqrt (5 * Xmax) :=
      Real.sqrt_le_sqrt (by linarith)
    have hdiv : ∑ d ∈ (D i).divisors, npms (5 * X i) d ≤ ∑ d ∈ (D i).divisors, F d :=
      Finset.sum_le_sum (fun d _ => npms_mono (by have := (hX i).2; omega) d)
    have hR1 : 2 * ((D i).totient : ℝ) * Real.log (D i) * Real.log (5 * X i) / Real.log 2 ≤
        2 * (Dmax : ℝ) * Real.log Dmax * Real.log (5 * Xmax) / Real.log 2 := by
      apply div_le_div_of_nonneg_right _ hl2.le
      gcongr
    have hR2 : ((D i).totient : ℝ) * (2 * Real.sqrt (5 * X i) * Real.log (5 * X i)) ≤
        (Dmax : ℝ) * (2 * Real.sqrt (5 * Xmax) * Real.log (5 * Xmax)) := by
      gcongr
    linarith
  -- weighted sum
  have hsplit : ∑ i, w i * (X i : ℝ) - ∑ i, w i * ((D i).totient : ℝ) *
        (((Finset.Ioc (X i) (5 * X i)).filter
          (fun p => p.Prime ∧ p ≡ b i [MOD D i])).card : ℝ) * Real.log (5 * X i) =
      ∑ i, w i * ((X i : ℝ) - ((D i).totient : ℝ) *
        (((Finset.Ioc (X i) (5 * X i)).filter (fun p => p.Prime ∧ p ≡ b i [MOD D i])).card : ℝ) *
        Real.log (5 * X i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsplit]
  have hstep1 : ∑ i, w i * ((X i : ℝ) - ((D i).totient : ℝ) *
        (((Finset.Ioc (X i) (5 * X i)).filter (fun p => p.Prime ∧ p ≡ b i [MOD D i])).card : ℝ) *
        Real.log (5 * X i)) ≤ ∑ i, wmax * (2 * ∑ d ∈ (D i).divisors, F d + Rmax) := by
    apply Finset.sum_le_sum
    intro i _
    have hnn : 0 ≤ 2 * ∑ d ∈ (D i).divisors, F d + Rmax := by
      have := Finset.sum_nonneg (fun d (_ : d ∈ (D i).divisors) => hF0 d)
      linarith
    calc w i * _ ≤ w i * (2 * ∑ d ∈ (D i).divisors, F d + Rmax) :=
          mul_le_mul_of_nonneg_left (hmem i) (hw i).1
      _ ≤ wmax * (2 * ∑ d ∈ (D i).divisors, F d + Rmax) :=
          mul_le_mul_of_nonneg_right (hw i).2 hnn
  -- swap the divisor sum
  have hswap : ∑ i, ∑ d ∈ (D i).divisors, F d =
      ∑ d ∈ Icc 1 Dmax, F d * ((Finset.univ.filter (fun i => d ∣ D i)).card : ℝ) := by
    have h1 : ∀ i, ∑ d ∈ (D i).divisors, F d = ∑ d ∈ Icc 1 Dmax, if d ∣ D i then F d else 0 :=
      fun i => sum_divisors_eq_sum_Icc F (hD i).1 (hD i).2
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hF1 : F 1 = 0 := npms_one _
  have hmult : ∑ d ∈ Icc 1 Dmax, F d * ((Finset.univ.filter (fun i => d ∣ D i)).card : ℝ) ≤
      η * Fintype.card ι * ∑ d ∈ Icc 1 Dmax, F d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    rcases (show d = 1 ∨ 1 < d by rw [Finset.mem_Icc] at hd; omega) with rfl | hd1
    · rw [hF1]; simp
    · rw [mul_comm (η * _)]
      exact mul_le_mul_of_nonneg_left (hη d hd1) (hF0 d)
  -- T5
  have hT5 := h5' (5 * Xmax) Dmax (by omega) hDmax1
  have hFle : ∑ d ∈ Icc 1 Dmax, F d ≤ ∑ d ∈ Icc 1 Dmax, (d:ℝ) * (npms (5 * Xmax) d / (d.totient : ℝ)) := by
    apply Finset.sum_le_sum
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hφd : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    have hF : F d = npms (5 * Xmax) d := rfl
    rw [hF, mul_div_assoc', le_div_iff₀ hφ, mul_comm (d:ℝ)]
    exact mul_le_mul_of_nonneg_left hφd (npms_nonneg _ _)
  -- simplify the T5 bound
  have hx5 : (((5 * Xmax : ℕ) : ℝ)) = 5 * (Xmax : ℝ) := by push_cast; ring
  rw [hx5] at hT5
  have h5X : (1 : ℝ) ≤ 5 * Xmax := by linarith
  have h5X0 : (0 : ℝ) < 5 * Xmax := by linarith
  have hD6 : (Dmax : ℝ) ^ 6 ≤ 5 * Xmax := by linarith
  have hDrt : (Dmax : ℝ) ≤ (5 * (Xmax : ℝ)) ^ (1/6 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hD6 (by norm_num : (0:ℝ) ≤ 1/6)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((6:ℕ):ℝ) * (1/6) = 1 by norm_num,
      Real.rpow_one] at h
  have hD2rt : (Dmax : ℝ) ^ 2 ≤ (5 * (Xmax : ℝ)) ^ (1/3 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hD6 (by norm_num : (0:ℝ) ≤ 1/3)
    rwa [show (Dmax : ℝ) ^ 6 = ((Dmax : ℝ) ^ 2) ^ (3:ℕ) by ring, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), show ((3:ℕ):ℝ) * (1/3) = 1 by norm_num,
      Real.rpow_one] at h
  have hb1 : (5 * (Xmax:ℝ)) ^ (5/6:ℝ) * Dmax ≤ 5 * Xmax := by
    calc (5 * (Xmax:ℝ)) ^ (5/6:ℝ) * Dmax ≤ (5 * (Xmax:ℝ)) ^ (5/6:ℝ) * (5 * (Xmax:ℝ)) ^ (1/6:ℝ) :=
          mul_le_mul_of_nonneg_left hDrt (by positivity)
      _ = 5 * Xmax := by rw [← Real.rpow_add h5X0]; norm_num
  have hb2 : (5 * (Xmax:ℝ)) ^ (1/2:ℝ) * (Dmax:ℝ) ^ 2 ≤ 5 * Xmax := by
    calc (5 * (Xmax:ℝ)) ^ (1/2:ℝ) * (Dmax:ℝ) ^ 2 ≤ (5 * (Xmax:ℝ)) ^ (1/2:ℝ) * (5 * (Xmax:ℝ)) ^ (1/3:ℝ) :=
          mul_le_mul_of_nonneg_left hD2rt (by positivity)
      _ = (5 * (Xmax:ℝ)) ^ (5/6:ℝ) := by rw [← Real.rpow_add h5X0]; norm_num
      _ ≤ (5 * (Xmax:ℝ)) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le h5X (by norm_num)
      _ = 5 * Xmax := Real.rpow_one _
  have hlog3 : Real.log (5 * (Xmax:ℝ) * Dmax) ≤ 3 * Real.log Xmax := by
    have hle : 5 * (Xmax:ℝ) * Dmax ≤ (Xmax : ℝ) ^ 3 := by
      have h1 : 5 * (Dmax:ℝ) ≤ Xmax * Xmax := mul_le_mul hXmR hDXR (by positivity) (by positivity)
      calc 5 * (Xmax:ℝ) * Dmax = Xmax * (5 * Dmax) := by ring
        _ ≤ Xmax * (Xmax * Xmax) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Xmax : ℝ) ^ 3 := by ring
    calc Real.log (5 * (Xmax:ℝ) * Dmax) ≤ Real.log ((Xmax:ℝ) ^ 3) :=
          Real.log_le_log (by positivity) hle
      _ = 3 * Real.log Xmax := by rw [Real.log_pow]; norm_num
  have hlog0 : 0 ≤ Real.log (5 * (Xmax:ℝ) * Dmax) := Real.log_nonneg (by nlinarith)
  have hT5' : ∑ d ∈ Icc 1 Dmax, F d ≤ C5 * (27 * Real.log Xmax ^ 3) * (15 * Xmax) := by
    refine hFle.trans (hT5.trans ?_)
    have hc3 : Real.log (5 * (Xmax:ℝ) * Dmax) ^ 3 ≤ 27 * Real.log Xmax ^ 3 := by
      calc Real.log (5 * (Xmax:ℝ) * Dmax) ^ 3 ≤ (3 * Real.log Xmax) ^ 3 :=
            pow_le_pow_left₀ hlog0 hlog3 3
        _ = 27 * Real.log Xmax ^ 3 := by ring
    have hbr : 5 * (Xmax:ℝ) + (5 * (Xmax:ℝ)) ^ (5/6:ℝ) * Dmax + (5 * (Xmax:ℝ)) ^ (1/2:ℝ) * (Dmax:ℝ) ^ 2
        ≤ 15 * Xmax := by linarith
    have hbr0 : 0 ≤ 5 * (Xmax:ℝ) + (5 * (Xmax:ℝ)) ^ (5/6:ℝ) * Dmax +
        (5 * (Xmax:ℝ)) ^ (1/2:ℝ) * (Dmax:ℝ) ^ 2 := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc3 hC5.le) hbr hbr0 (by positivity)
  -- Rmax ≤ 14 Dmax √Xmax log Xmax
  have hRm : Rmax ≤ 14 * ((Dmax : ℝ) * Real.sqrt Xmax * Real.log Xmax) := by
    have hlX : Real.log Xmax ≤ 2 * Real.sqrt Xmax := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0:ℝ) < Xmax))
      rw [Real.log_sqrt (by linarith)] at h1
      linarith
    have hlD : Real.log (Dmax : ℝ) ≤ Real.sqrt Xmax / 3 := by
      have h6 : 6 * Real.log (Dmax : ℝ) ≤ Real.log Xmax := by
        have e6 : Real.log ((Dmax : ℝ) ^ 6) = 6 * Real.log (Dmax : ℝ) := by
          rw [Real.log_pow]; norm_num
        rw [← e6]; exact Real.log_le_log (by positivity) (by exact_mod_cast hDX)
      linarith
    have hlD0 : 0 ≤ Real.log (Dmax : ℝ) := Real.log_nonneg hDmR
    have hl5 : Real.log (5 * (Xmax : ℝ)) ≤ 2 * Real.log Xmax := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      linarith [Real.log_le_log (by norm_num) hXmR]
    have hl50 : 0 ≤ Real.log (5 * (Xmax : ℝ)) := Real.log_nonneg (by linarith)
    have hinv : 2 / Real.log 2 ≤ 3 := by
      rw [div_le_iff₀ hl2]; linarith [Real.log_two_gt_d9]
    have hs5 : Real.sqrt (5 * (Xmax : ℝ)) ≤ 3 * Real.sqrt Xmax := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 5 ≤ 3 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right this hsqXm
    have hDm0 : (0 : ℝ) ≤ Dmax := by linarith
    have hA : 2 * (Dmax : ℝ) * Real.log Dmax * Real.log (5 * Xmax) / Real.log 2 ≤
        2 * ((Dmax : ℝ) * Real.sqrt Xmax * Real.log Xmax) := by
      have e : 2 * (Dmax : ℝ) * Real.log Dmax * Real.log (5 * Xmax) / Real.log 2 =
          (2 / Real.log 2) * ((Dmax : ℝ) * Real.log Dmax * Real.log (5 * Xmax)) := by ring
      rw [e]
      calc (2 / Real.log 2) * ((Dmax : ℝ) * Real.log Dmax * Real.log (5 * Xmax))
          ≤ 3 * ((Dmax : ℝ) * (Real.sqrt Xmax / 3) * (2 * Real.log Xmax)) := by
            apply mul_le_mul hinv _ (by positivity) (by norm_num)
            gcongr
        _ = 2 * ((Dmax : ℝ) * Real.sqrt Xmax * Real.log Xmax) := by ring
    have hB : (Dmax : ℝ) * (2 * Real.sqrt (5 * Xmax) * Real.log (5 * Xmax)) ≤
        12 * ((Dmax : ℝ) * Real.sqrt Xmax * Real.log Xmax) := by
      calc (Dmax : ℝ) * (2 * Real.sqrt (5 * Xmax) * Real.log (5 * Xmax))
          ≤ (Dmax : ℝ) * (2 * (3 * Real.sqrt Xmax) * (2 * Real.log Xmax)) := by gcongr
        _ = 12 * ((Dmax : ℝ) * Real.sqrt Xmax * Real.log Xmax) := by ring
    show 2 * (Dmax : ℝ) * Real.log Dmax * Real.log (5 * Xmax) / Real.log 2 +
      (Dmax : ℝ) * (2 * Real.sqrt (5 * Xmax) * Real.log (5 * Xmax)) ≤ _
    linarith
  -- assemble
  have hsumF : ∑ i, wmax * (2 * (∑ d ∈ (D i).divisors, F d) + Rmax) =
      wmax * (2 * (∑ i, ∑ d ∈ (D i).divisors, F d) + Fintype.card ι * Rmax) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hstep2 := hstep1.trans_eq (hsumF.trans (by rw [hswap]))
  have hP0 : 0 ≤ ∑ d ∈ Icc 1 Dmax, F d := Finset.sum_nonneg (fun d _ => hF0 d)
  have hηc : 0 ≤ η * Fintype.card ι := mul_nonneg hη0 hcR.le
  have hA1 : ∑ d ∈ Icc 1 Dmax, F d * ((Finset.univ.filter (fun i => d ∣ D i)).card : ℝ) ≤
      η * Fintype.card ι * (C5 * (27 * Real.log Xmax ^ 3) * (15 * Xmax)) :=
    hmult.trans (mul_le_mul_of_nonneg_left hT5' hηc)
  have hfinal : wmax * (2 * (∑ d ∈ Icc 1 Dmax, F d * ((Finset.univ.filter (fun i => d ∣ D i)).card : ℝ)) +
      Fintype.card ι * Rmax) ≤ wmax * (2 * (η * Fintype.card ι * (C5 * (27 * Real.log Xmax ^ 3) * (15 * Xmax))) +
      Fintype.card ι * (14 * ((Dmax : ℝ) * Real.sqrt Xmax * Real.log Xmax))) := by
    apply mul_le_mul_of_nonneg_left _ hwmax
    have := mul_le_mul_of_nonneg_left hRm hcR.le
    linarith
  refine hstep2.trans (hfinal.trans ?_)
  have hT1 : 0 ≤ η * Real.log Xmax ^ 3 * Xmax := by positivity
  have hT2 : 0 ≤ (Dmax : ℝ) * Real.sqrt Xmax * Real.log Xmax := by positivity
  have e : wmax * (2 * (η * Fintype.card ι * (C5 * (27 * Real.log Xmax ^ 3) * (15 * Xmax))) +
      Fintype.card ι * (14 * ((Dmax : ℝ) * Real.sqrt Xmax * Real.log Xmax))) =
      wmax * Fintype.card ι * (810 * C5 * (η * Real.log Xmax ^ 3 * Xmax) +
        14 * ((Dmax : ℝ) * Real.sqrt Xmax * Real.log Xmax)) := by ring
  rw [e]
  have hwc : 0 ≤ wmax * Fintype.card ι := mul_nonneg hwmax hcR.le
  calc wmax * Fintype.card ι * (810 * C5 * (η * Real.log Xmax ^ 3 * Xmax) +
        14 * ((Dmax : ℝ) * Real.sqrt Xmax * Real.log Xmax))
      ≤ wmax * Fintype.card ι * ((810 * C5 + 14) * (η * Real.log Xmax ^ 3 * Xmax +
        (Dmax : ℝ) * Real.sqrt Xmax * Real.log Xmax)) := by
        apply mul_le_mul_of_nonneg_left _ hwc
        nlinarith [mul_nonneg hC5.le hT2, mul_nonneg hC5.le hT1]
    _ = (810 * C5 + 14) * wmax * Fintype.card ι * (η * Real.log Xmax ^ 3 * Xmax +
        (Dmax : ℝ) * Real.sqrt Xmax * Real.log Xmax) := by ring


end WE14Tau

/-! ## The two inputs from the kits, and the assembly -/

-- wE12 11 Dec 2026: FIXED Assembly section for the erdos-122 H3/BV leaf (replaces the old one whose
-- `simp only [e1] at h` failed). Place it after the T4Kit and T5Kit sections and after namespace WE14Tau
-- (T4, T5 defs). Compiled clean together with the T4 kit (.oma/scratch/wE12/e122/T4test.lean, 56 s, peak 2.85 GB).
-- Needs `open scoped Classical` (DecidableEq / DecidablePred for DirichletCharacter in the T4 statement).
section Assembly

open Finset ArithmeticFunction BombieriVinogradov BombieriVinogradov.WeightedBombieriVinogradov
open scoped Classical

theorem t5_holds : WE14Tau.T5 :=
  OMA_LS8_H2.sol

theorem t4_holds : WE14Tau.T4 := by
  intro X N a y hX hN ha hy
  haveI : NeZero N := ⟨hN.ne'⟩
  have hX' : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hy' : y ≤ ⌊(X : ℝ)⌋₊ := by simpa using hy
  have h := abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
    (ZMod.unitOfCoprime a ha) hX' hy'
  have hL : psiProgression y N ((ZMod.unitOfCoprime a ha : (ZMod N)ˣ) : ZMod N) -
        psiGlobal y / (N.totient : ℝ) =
      ∑ n ∈ Icc 1 y, (if (n : ZMod N) = (a : ZMod N) then (Λ n : ℝ) else 0)
        - (∑ n ∈ Icc 1 y, (Λ n : ℝ)) / N.totient := by
    unfold psiProgression psiGlobal
    rw [ZMod.coe_unitOfCoprime]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : (n : ZMod N) = (a : ZMod N)
    · rw [if_pos hn, if_pos hn.symm]
    · rw [if_neg hn, if_neg (fun e => hn e.symm)]
  have hR : Finset.sum N.divisors (fun d => Finset.sum ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => VaughanMeanValue.maximalPsiNorm (X : ℝ) chi)) =
      ∑ d ∈ N.divisors, ∑ χ ∈ ((Finset.univ.filter
          (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
          (Finset.range (X + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
            (Λ n : ℂ) * χ (n : ZMod d)‖) := by
    apply Finset.sum_congr rfl
    intro d _
    have hset : (LargeSieve.primitiveCharacters d).erase 1 = (Finset.univ.filter
        (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1 := by
      ext χ
      simp [LargeSieve.primitiveCharacters]
    rw [hset]
    apply Finset.sum_congr rfl
    intro χ _
    simp only [VaughanMeanValue.maximalPsiNorm, VaughanMeanValue.psiCharacterSum, Nat.floor_natCast]
  rw [hL, hR] at h
  exact h

end Assembly



section PrimePairAnalytic

open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith

/-- **Mertens' first theorem.** For real `x ≥ 1`,
`|∑_{p ≤ x} log p / p - log x| ≤ log 4 + log 2 + 1 + primePowerConst`. -/
theorem abs_sum_log_div_sub_log_le (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ mertens1Const + Real.log 2 := by
  have h := abs_sum_log_div_sub_log_le_nat ⌊x⌋₊
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x hx
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' first theorem**, existential form. -/
theorem mertens1 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ C :=
  ⟨mertens1Const + Real.log 2, fun x hx => abs_sum_log_div_sub_log_le x (by linarith)⟩

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

theorem abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mertensG N - mertensG 2| ≤ (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n hn
    calc |mertensG (n + 1) - mertensG 2|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def mertens2NatConst : ℝ :=
  |mertensG 2| + (2 * mertens1Const + 1) / Real.log 2

theorem mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold mertens1Const; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlN0 : 0 < Real.log N := by linarith
  have hG := abs_mertensG_sub_le N hN
  have hR := abs_sum_log_div_sub_log_le_nat N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) =
      mertensG 2 + (mertensG N - mertensG 2) +
        ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N := by
    rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
    unfold mertensG; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| ≤
      mertens1Const / Real.log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ mertens1Const / Real.log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ mertens1Const / Real.log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
      (mertens1Const + 1) / Real.log 2 := by
    have : 0 ≤ 1 / Real.log N := by positivity
    have : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
        (mertens1Const + 1) * (1 / Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (mertens1Const + 1)]
    exact this
  have h3 : mertens2NatConst =
      |mertensG 2| + (mertens1Const + 1) / Real.log 2 + mertens1Const / Real.log 2 := by
    unfold mertens2NatConst; ring
  rw [h3]
  calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := abs_add_le _ _
    _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem log_log_floor_le (x : ℝ) (hx : 2 ≤ x) :
    Real.log (Real.log ⌊x⌋₊) ≤ Real.log (Real.log x) ∧
      Real.log (Real.log x) ≤ Real.log (Real.log ⌊x⌋₊) + 1 := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN2r : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN2
  have hlN : Real.log 2 ≤ Real.log ⌊x⌋₊ := Real.log_le_log (by norm_num) hN2r
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN0 : 0 < Real.log ⌊x⌋₊ := by linarith
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x (by linarith)
  have hlx : 0 < Real.log x := by linarith
  constructor
  · exact Real.log_le_log hlN0 h1
  · have hq := Real.log_le_sub_one_of_pos (div_pos hlx hlN0)
    rw [Real.log_div hlx.ne' hlN0.ne'] at hq
    have : Real.log x / Real.log ⌊x⌋₊ - 1 ≤ 1 := by
      rw [div_sub_one hlN0.ne', div_le_iff₀ hlN0]; linarith
    linarith

/-- The constant in Mertens' second theorem over the reals. -/
noncomputable def mertens2Const : ℝ := mertens2NatConst + 1

/-- **Mertens' second theorem.** For real `x ≥ 2`,
`|∑_{p ≤ x} 1 / p - log log x| ≤ mertens2Const`. -/
theorem abs_sum_inv_sub_log_log_le (x : ℝ) (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ mertens2Const := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := abs_sum_inv_sub_log_log_le_nat ⌊x⌋₊ hN2
  obtain ⟨h1, h2⟩ := log_log_floor_le x hx
  unfold mertens2Const
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' second theorem**, existential form. -/
theorem mertens2 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C :=
  ⟨mertens2Const, abs_sum_inv_sub_log_log_le⟩


end OMALib.Mertens

end PrimePairAnalytic

namespace E122H4

open Finset Real

variable {α : Type*} [DecidableEq α]

noncomputable def e (w : α → ℝ) (P : Finset α) (m : ℕ) : ℝ :=
  ∑ A ∈ P.powersetCard m, ∏ p ∈ A, w p

omit [DecidableEq α] in
theorem e_zero (w : α → ℝ) (P : Finset α) : e w P 0 = 1 := by
  simp [e]

omit [DecidableEq α] in
theorem e_one (w : α → ℝ) (P : Finset α) : e w P 1 = ∑ p ∈ P, w p := by
  simp [e, powersetCard_one]

omit [DecidableEq α] in
theorem e_nonneg (w : α → ℝ) (hw : ∀ p, 0 ≤ w p) (P : Finset α) (m : ℕ) : 0 ≤ e w P m :=
  sum_nonneg (fun _ _ => prod_nonneg (fun p _ => hw p))

omit [DecidableEq α] in
theorem e_mono (w : α → ℝ) (hw : ∀ p, 0 ≤ w p) {P Q : Finset α} (h : P ⊆ Q) (m : ℕ) :
    e w P m ≤ e w Q m :=
  sum_le_sum_of_subset_of_nonneg (powersetCard_mono h)
    (fun _ _ _ => prod_nonneg (fun p _ => hw p))

/-- double counting: `(m+1) e_{m+1}(P) = Σ_p w p · e_m(P ∖ p)`. -/
theorem succ_mul_e (w : α → ℝ) (P : Finset α) (m : ℕ) :
    ((m : ℝ) + 1) * e w P (m + 1) = ∑ p ∈ P, w p * e w (P.erase p) m := by
  unfold e
  rw [mul_sum]
  have h1 : ∀ A ∈ P.powersetCard (m + 1), ((m : ℝ) + 1) * ∏ p ∈ A, w p
      = ∑ p ∈ A, w p * ∏ q ∈ A.erase p, w q := by
    intro A hA
    rw [mem_powersetCard] at hA
    have : ∀ p ∈ A, w p * ∏ q ∈ A.erase p, w q = ∏ q ∈ A, w q :=
      fun p hp => mul_prod_erase A w hp
    rw [sum_congr rfl this, sum_const, hA.2, nsmul_eq_mul]
    push_cast
    ring
  rw [sum_congr rfl h1]
  rw [sum_comm' (t' := P) (s' := fun p => (P.powersetCard (m + 1)).filter (fun A => p ∈ A))]
  · apply sum_congr rfl
    intro p hp
    rw [mul_sum]
    apply sum_nbij' (fun A => A.erase p) (fun B => insert p B)
    · intro A hA
      simp only [mem_filter, mem_powersetCard] at hA
      simp only [mem_powersetCard]
      refine ⟨erase_subset_erase p hA.1.1, ?_⟩
      rw [card_erase_of_mem hA.2, hA.1.2]
      rfl
    · intro B hB
      simp only [mem_powersetCard] at hB
      simp only [mem_filter, mem_powersetCard]
      have hpB : p ∉ B := fun h => (notMem_erase p P) (hB.1 h)
      refine ⟨⟨insert_subset hp (hB.1.trans (erase_subset p P)), ?_⟩, mem_insert_self p B⟩
      rw [card_insert_of_notMem hpB, hB.2]
    · intro A hA
      simp only [mem_filter] at hA
      exact insert_erase hA.2
    · intro B hB
      simp only [mem_powersetCard] at hB
      have hpB : p ∉ B := fun h => (notMem_erase p P) (hB.1 h)
      exact erase_insert hpB
    · intro A _
      rfl
  · intro A p
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨hA, hp⟩
      exact ⟨⟨hA, hp⟩, hA.1 hp⟩
    · rintro ⟨⟨hA, hp⟩, _⟩
      exact ⟨hA, hp⟩

/-- removing one point: `e_{m+1}(P) = e_{m+1}(P ∖ p) + w p · e_m(P ∖ p)`. -/
theorem e_erase (w : α → ℝ) {P : Finset α} {p : α} (hp : p ∈ P) (m : ℕ) :
    e w P (m + 1) = e w (P.erase p) (m + 1) + w p * e w (P.erase p) m := by
  have hP : P = insert p (P.erase p) := (insert_erase hp).symm
  have hnot : p ∉ P.erase p := notMem_erase p P
  unfold e
  conv_lhs => rw [hP, powersetCard_succ_insert hnot]
  rw [sum_union]
  · rw [sum_image]
    · congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro B hB
      rw [mem_powersetCard] at hB
      have hpB : p ∉ B := fun h => hnot (hB.1 h)
      rw [prod_insert hpB]
    · intro B hB B' hB' h
      simp only [mem_coe, mem_powersetCard] at hB hB'
      have hpB : p ∉ B := fun h => hnot (hB.1 h)
      have hpB' : p ∉ B' := fun h => hnot (hB'.1 h)
      rw [← erase_insert hpB, ← erase_insert hpB', h]
  · rw [disjoint_left]
    intro A hA hA'
    rw [mem_powersetCard] at hA
    rw [mem_image] at hA'
    obtain ⟨B, _, rfl⟩ := hA'
    exact hnot (hA.1 (mem_insert_self p B))

/-- upper bound `m! e_m ≤ S1^m`. -/
theorem fact_mul_e_le (w : α → ℝ) (hw : ∀ p, 0 ≤ w p) (P : Finset α) (m : ℕ) :
    (m.factorial : ℝ) * e w P m ≤ (∑ p ∈ P, w p) ^ m := by
  induction m with
  | zero => simp [e_zero]
  | succ m ih =>
    have hS : 0 ≤ ∑ p ∈ P, w p := sum_nonneg (fun p _ => hw p)
    have h1 : ((m : ℝ) + 1) * e w P (m + 1) ≤ (∑ p ∈ P, w p) * e w P m := by
      rw [succ_mul_e, sum_mul]
      apply sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (e_mono w hw (erase_subset p P) m) (hw p)
    have hf : ((m + 1).factorial : ℝ) = (m.factorial : ℝ) * ((m : ℝ) + 1) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfpos : (0 : ℝ) ≤ m.factorial := by positivity
    calc ((m + 1).factorial : ℝ) * e w P (m + 1)
        = (m.factorial : ℝ) * (((m : ℝ) + 1) * e w P (m + 1)) := by rw [hf]; ring
      _ ≤ (m.factorial : ℝ) * ((∑ p ∈ P, w p) * e w P m) :=
          mul_le_mul_of_nonneg_left h1 hfpos
      _ = (∑ p ∈ P, w p) * ((m.factorial : ℝ) * e w P m) := by ring
      _ ≤ (∑ p ∈ P, w p) * (∑ p ∈ P, w p) ^ m := mul_le_mul_of_nonneg_left ih hS
      _ = (∑ p ∈ P, w p) ^ (m + 1) := by ring

/-- step: `(m+2) e_{m+2} ≥ S1 e_{m+1} − S2 e_m`. -/
theorem step (w : α → ℝ) (hw : ∀ p, 0 ≤ w p) (P : Finset α) (m : ℕ) :
    (∑ p ∈ P, w p) * e w P (m + 1) - (∑ p ∈ P, w p ^ 2) * e w P m ≤
      ((m : ℝ) + 2) * e w P (m + 2) := by
  have h := succ_mul_e w P (m + 1)
  push_cast at h
  have h2 : ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 := by ring
  rw [h2] at h
  rw [h, sum_mul, sum_mul, ← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  have he := e_erase w hp m
  have hmono := e_mono w hw (erase_subset p P) m
  have hwp := hw p
  -- e(P∖p, m+1) = e(P, m+1) − w p · e(P∖p, m) ≥ e(P, m+1) − w p · e(P, m)
  have : e w P (m + 1) - w p * e w P m ≤ e w (P.erase p) (m + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hmono hwp]
  nlinarith [mul_le_mul_of_nonneg_left this hwp]

/-- T10: `(m+2)! e_{m+2} ≥ S1^{m+2} − ((m+2)(m+1)/2) S2 S1^m`. -/
theorem lower (w : α → ℝ) (hw : ∀ p, 0 ≤ w p) (P : Finset α) (m : ℕ) :
    (∑ p ∈ P, w p) ^ (m + 2) - ((m : ℝ) + 2) * ((m : ℝ) + 1) / 2 * (∑ p ∈ P, w p ^ 2) *
      (∑ p ∈ P, w p) ^ m ≤ ((m + 2).factorial : ℝ) * e w P (m + 2) := by
  set S1 := ∑ p ∈ P, w p with hS1
  set S2 := ∑ p ∈ P, w p ^ 2 with hS2
  have hS1n : 0 ≤ S1 := sum_nonneg (fun p _ => hw p)
  have hS2n : 0 ≤ S2 := sum_nonneg (fun p _ => sq_nonneg (w p))
  induction m with
  | zero =>
    have hs := step w hw P 0
    rw [e_one, e_zero] at hs
    simp only [Nat.cast_zero, zero_add] at hs ⊢
    have : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [this]
    nlinarith [hs]
  | succ m ih =>
    have hs : S1 * e w P (m + 2) - S2 * e w P (m + 1) ≤ ((m : ℝ) + 3) * e w P (m + 3) := by
      have hs0 := step w hw P (m + 1)
      have h' : (((m + 1 : ℕ) : ℝ) + 2) = (m : ℝ) + 3 := by push_cast; ring
      rw [h'] at hs0
      exact hs0
    have hup : ((m + 1).factorial : ℝ) * e w P (m + 1) ≤ S1 ^ (m + 1) := fact_mul_e_le w hw P (m + 1)
    have hf3 : ((m + 3).factorial : ℝ) = ((m + 2).factorial : ℝ) * ((m : ℝ) + 3) := by
      rw [show m + 3 = (m + 2) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
    have hf2 : ((m + 2).factorial : ℝ) = ((m + 1).factorial : ℝ) * ((m : ℝ) + 2) := by
      rw [show m + 2 = (m + 1) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
    have hF : (0 : ℝ) ≤ ((m + 2).factorial : ℝ) := by positivity
    have h3 : ((m + 2).factorial : ℝ) * (S1 * e w P (m + 2) - S2 * e w P (m + 1)) ≤
        ((m + 3).factorial : ℝ) * e w P (m + 3) := by
      rw [hf3]
      have := mul_le_mul_of_nonneg_left hs hF
      linarith
    have h4 : ((m + 2).factorial : ℝ) * (S1 * e w P (m + 2) - S2 * e w P (m + 1)) =
        S1 * (((m + 2).factorial : ℝ) * e w P (m + 2)) -
          S2 * ((m : ℝ) + 2) * (((m + 1).factorial : ℝ) * e w P (m + 1)) := by
      rw [hf2]; ring
    have h5 := mul_le_mul_of_nonneg_left ih hS1n
    have h6 := mul_le_mul_of_nonneg_left hup (by positivity : (0 : ℝ) ≤ S2 * ((m : ℝ) + 2))
    have hc : (((m + 1 : ℕ) : ℝ) + 2) * (((m + 1 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 3) * ((m : ℝ) + 2) / 2 := by
      push_cast; ring
    rw [hc]
    show S1 ^ (m + 3) - ((m : ℝ) + 3) * ((m : ℝ) + 2) / 2 * S2 * S1 ^ (m + 1) ≤
      ((m + 3).factorial : ℝ) * e w P (m + 3)
    have hp3 : S1 ^ (m + 3) = S1 * S1 ^ (m + 2) := by ring
    have hp1 : S1 ^ (m + 1) = S1 * S1 ^ m := by ring
    rw [hp3, hp1]
    rw [hp1] at h6
    nlinarith [h3, h4, h5, h6]


/-! ## Elementary bounds for the weights `1/p` -/

/-- `Σ_{p ∈ P} (1/p)² ≤ 1` for a finite set of integers `≥ 2`. -/
theorem sum_inv_sq_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    ∑ p ∈ P, ((1 : ℝ) / p) ^ 2 ≤ 1 := by
  have hsub : P ⊆ Ioo 1 (P.sup id + 1) := by
    intro p hp
    rw [mem_Ioo]
    exact ⟨hP p hp, Nat.lt_succ_of_le (le_sup (f := id) hp)⟩
  calc ∑ p ∈ P, ((1 : ℝ) / p) ^ 2 = ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by
        apply sum_congr rfl
        intro p _
        rw [div_pow, one_pow, one_div]
    _ ≤ ∑ i ∈ Ioo 1 (P.sup id + 1), ((i : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ ≤ (2 : ℝ) / (((1 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le 1 _
    _ = 1 := by norm_num

/-- Newton-type bound with `S₂ ≤ 1`: `m! e_m ≥ S₁^m / 2` when `2 ≤ m ≤ S₁`. -/
theorem fact_mul_e_ge_half (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) (m : ℕ) (hm2 : 2 ≤ m)
    (hmS : (m : ℝ) ≤ ∑ p ∈ P, (1 : ℝ) / p) :
    (∑ p ∈ P, (1 : ℝ) / p) ^ m / 2 ≤ (m.factorial : ℝ) * e (fun p : ℕ => (1 : ℝ) / p) P m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hw : ∀ p : ℕ, 0 ≤ (1 : ℝ) / p := fun p => by positivity
  have hlow := lower (fun p : ℕ => (1 : ℝ) / p) hw P m'
  beta_reduce at hlow
  set S1 := ∑ p ∈ P, (1 : ℝ) / p with hS1
  set S2 := ∑ p ∈ P, ((1 : ℝ) / p) ^ 2 with hS2
  have hS2le : S2 ≤ 1 := sum_inv_sq_le_one P hP
  have hS1n : 0 ≤ S1 := sum_nonneg (fun p _ => hw p)
  have hS2n : 0 ≤ S2 := sum_nonneg (fun p _ => sq_nonneg _)
  have hmS' : (m' : ℝ) + 2 ≤ S1 := by push_cast at hmS; linarith
  have hc : ((m' : ℝ) + 2) * ((m' : ℝ) + 1) / 2 ≤ S1 ^ 2 / 2 := by
    have h0 : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
    have h1 : ((m' : ℝ) + 2) * ((m' : ℝ) + 1) ≤ S1 * S1 := by
      apply mul_le_mul hmS' (by linarith) (by linarith) hS1n
    nlinarith
  have hpm : 0 ≤ S1 ^ m' := pow_nonneg hS1n _
  have key : ((m' : ℝ) + 2) * ((m' : ℝ) + 1) / 2 * S2 * S1 ^ m' ≤ S1 ^ (m' + 2) / 2 := by
    have hc0 : 0 ≤ ((m' : ℝ) + 2) * ((m' : ℝ) + 1) / 2 := by positivity
    calc ((m' : ℝ) + 2) * ((m' : ℝ) + 1) / 2 * S2 * S1 ^ m'
        ≤ S1 ^ 2 / 2 * 1 * S1 ^ m' := by
          apply mul_le_mul_of_nonneg_right _ hpm
          exact mul_le_mul hc hS2le hS2n (by positivity)
      _ = S1 ^ (m' + 2) / 2 := by ring
  linarith

/-- Stirling's upper bound `m! ≤ e √m (m/e)^m` for `m ≥ 1`, from the antitone Stirling sequence. -/
theorem factorial_le_stirling_upper (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ exp 1 * √(m : ℝ) * ((m : ℝ) / exp 1) ^ m := by
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1))
  have e1 : m - 1 + 1 = m := by omega
  simp only [Function.comp_apply, Nat.succ_eq_add_one, e1, zero_add, Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < √(2 * (m : ℝ)) * ((m : ℝ) / exp 1) ^ m := by positivity
  rw [div_le_iff₀ hpos] at h
  have hs : √(2 * (m : ℝ)) = √2 * √(m : ℝ) := Real.sqrt_mul (by norm_num) _
  rw [hs] at h
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  calc (m.factorial : ℝ) ≤ exp 1 / √2 * (√2 * √(m : ℝ) * ((m : ℝ) / exp 1) ^ m) := h
    _ = exp 1 * √(m : ℝ) * ((m : ℝ) / exp 1) ^ m := by field_simp

/-- `e_m(1/p) ≥ exp S₁ / (2 e² √S₁)` for `m = ⌊S₁⌋`, `S₁ = Σ_{p∈P} 1/p ≥ 2`. -/
theorem e_floor_ge (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) (hS : 2 ≤ ∑ p ∈ P, (1 : ℝ) / p) :
    exp (∑ p ∈ P, (1 : ℝ) / p) / (2 * exp 2 * √(∑ p ∈ P, (1 : ℝ) / p)) ≤
      e (fun p : ℕ => (1 : ℝ) / p) P ⌊∑ p ∈ P, (1 : ℝ) / p⌋₊ := by
  set S1 := ∑ p ∈ P, (1 : ℝ) / p with hS1
  set m := ⌊S1⌋₊ with hm
  have hS1pos : 0 < S1 := by linarith
  have hmS : (m : ℝ) ≤ S1 := Nat.floor_le hS1pos.le
  have hSm : S1 < m + 1 := Nat.lt_floor_add_one S1
  have hm2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast hS)
  have hmpos : (0 : ℝ) < m := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  have hnewton := fact_mul_e_ge_half P hP m hm2 hmS
  have hst := factorial_le_stirling_upper m (by omega)
  have hFpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  set E := e (fun p : ℕ => (1 : ℝ) / p) P m with hE
  have h2 : S1 ^ m / (2 * (m.factorial : ℝ)) ≤ E := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h3 : S1 ^ m / (2 * (exp 1 * √(m : ℝ) * ((m : ℝ) / exp 1) ^ m)) ≤
      S1 ^ m / (2 * (m.factorial : ℝ)) := by
    apply div_le_div_of_nonneg_left (pow_nonneg hS1pos.le _) (by positivity)
    linarith
  have hpow : ((m : ℝ) / exp 1) ^ m = (m : ℝ) ^ m / exp (m : ℝ) := by
    rw [div_pow, Real.exp_one_pow]
  have hmm : (m : ℝ) ^ m ≤ S1 ^ m := pow_le_pow_left₀ hmpos.le hmS m
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hmpos
  have key2 : exp (m : ℝ) / (2 * exp 1 * √(m : ℝ)) ≤
      S1 ^ m / (2 * (exp 1 * √(m : ℝ) * ((m : ℝ) / exp 1) ^ m)) := by
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : exp (m : ℝ) * (2 * (exp 1 * √(m : ℝ) * ((m : ℝ) ^ m / exp (m : ℝ)))) =
        (m : ℝ) ^ m * (2 * exp 1 * √(m : ℝ)) := by
      field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_right hmm (by positivity)
  have key : exp S1 / (2 * exp 2 * √S1) ≤ exp (m : ℝ) / (2 * exp 1 * √(m : ℝ)) := by
    have hexp : exp S1 ≤ exp (m : ℝ) * exp 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsqrt : √(m : ℝ) ≤ √S1 := Real.sqrt_le_sqrt hmS
    have he2 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
    rw [div_le_div_iff₀ (by positivity) (by positivity), he2]
    calc exp S1 * (2 * exp 1 * √(m : ℝ)) ≤ (exp (m : ℝ) * exp 1) * (2 * exp 1 * √S1) := by
          apply mul_le_mul hexp _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = exp (m : ℝ) * (2 * (exp 1 * exp 1) * √S1) := by ring
  linarith

/-! ## Products of distinct primes -/

/-- `Σ_{s ∈ S} 1/s = e_m(1/p)` where `S` = products of `m` distinct primes of `P`. -/
theorem sum_image_prod_eq_e (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m : ℕ) :
    ∑ s ∈ (P.powersetCard m).image (fun A => ∏ p ∈ A, p), (1 : ℝ) / s =
      e (fun p : ℕ => (1 : ℝ) / p) P m := by
  rw [sum_image]
  · unfold e
    apply sum_congr rfl
    intro A _
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    simp only [one_div]
  · intro A hA B hB hAB
    have hA' : ∀ p ∈ A, p.Prime := fun p hp => hP p ((mem_powersetCard.mp hA).1 hp)
    have hB' : ∀ p ∈ B, p.Prime := fun p hp => hP p ((mem_powersetCard.mp hB).1 hp)
    have h := congrArg Nat.primeFactors hAB
    simp only at h
    rwa [Nat.primeFactors_prod hA', Nat.primeFactors_prod hB'] at h

/-! ## Mertens: the reciprocal sum over primes `≤ z` outside a pool -/

/-- the pool `(2Y, 5Y]` has reciprocal prime sum `≤ 3/2`. -/
theorem sum_inv_pool_le (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ p ∈ (Ioc (2 * Y) (5 * Y)).filter Nat.Prime, (1 : ℝ) / p ≤ 3 / 2 := by
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  calc ∑ p ∈ (Ioc (2 * Y) (5 * Y)).filter Nat.Prime, (1 : ℝ) / p
      ≤ ∑ p ∈ Ioc (2 * Y) (5 * Y), (1 : ℝ) / p :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ ∑ _p ∈ Ioc (2 * Y) (5 * Y), (1 : ℝ) / (2 * Y) := by
        apply sum_le_sum
        intro p hp
        rw [mem_Ioc] at hp
        have : (2 * (Y : ℝ)) ≤ p := by exact_mod_cast hp.1.le
        exact one_div_le_one_div_of_le (by positivity) this
    _ = (3 * Y : ℕ) * ((1 : ℝ) / (2 * Y)) := by
        rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
        congr 2
        omega
    _ = 3 / 2 := by push_cast; field_simp

/-- `Σ_{p ≤ z, p ∉ Pool} 1/p ≥ log log z − C₂ − B` (Mertens' second theorem). -/
theorem sum_inv_primes_excl_ge (z : ℝ) (hz : 2 ≤ z) (Pool : Finset ℕ) (B : ℝ)
    (hB : ∑ p ∈ Pool, (1 : ℝ) / p ≤ B) :
    Real.log (Real.log z) - OMALib.Mertens.mertens2Const - B ≤
      ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => p ∉ Pool), (1 : ℝ) / p := by
  have hM := OMALib.Mertens.abs_sum_inv_sub_log_log_le z hz
  rw [abs_le] at hM
  have hsplit := sum_filter_add_sum_filter_not (Nat.primesLE ⌊z⌋₊) (fun p => p ∉ Pool)
    (fun p => (1 : ℝ) / p)
  have hin : ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => ¬ p ∉ Pool), (1 : ℝ) / p ≤ B := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hB
    intro p hp
    simpa using (mem_filter.mp hp).2
  linarith [hM.1]

/-- upper bound `Σ_{p ≤ z, p ∉ Pool} 1/p ≤ log log z + C₂`. -/
theorem sum_inv_primes_excl_le (z : ℝ) (hz : 2 ≤ z) (Pool : Finset ℕ) :
    ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => p ∉ Pool), (1 : ℝ) / p ≤
      Real.log (Real.log z) + OMALib.Mertens.mertens2Const := by
  have hM := OMALib.Mertens.abs_sum_inv_sub_log_log_le z hz
  rw [abs_le] at hM
  have h1 : ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => p ∉ Pool), (1 : ℝ) / p ≤
      ∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  linarith [hM.2]

/-! ## H4: the lower bound for `Σ_{s∈S} 1/s` -/

/-- the prime set of the interface equals the Mertens prime set with `E` removed. -/
theorem primes_sdiff_eq (z : ℕ) (E : Finset ℕ) :
    ((Finset.range (z + 1)).filter Nat.Prime) \ E =
      (Nat.primesLE ⌊(z : ℝ)⌋₊).filter (fun p => p ∉ E) := by
  rw [Nat.floor_natCast]
  ext p
  simp only [mem_sdiff, mem_filter, Nat.primesLE, Nat.primesBelow, mem_range]

end E122H4

/-! ## The interface statement (verbatim copy of `WE14Tau.H4_ESym`, .oma/scratch/wE14/interface.lean) -/

namespace WE14Tau

open Finset Real Filter ArithmeticFunction
open scoped Classical

/-- **H4.** For every set `E` with `∑_{p ∈ E} 1/p ≤ 2` and any `M ≥ c1 · log log z + c2`, some `m ≤ M` has
`e_m := ∑_{A ⊆ primes ≤ z minus E, |A| = m} ∏_{p ∈ A} 1/p ≥ c · log z / (M + 1)`. -/
def H4_ESym : Prop :=
  ∃ c > (0:ℝ), ∃ c1 c2 : ℝ, ∃ z0 : ℕ, ∀ z : ℕ, z0 ≤ z → ∀ E : Finset ℕ,
    (∑ p ∈ E, (1 : ℝ) / p) ≤ 2 → ∀ M : ℕ, c1 * Real.log (Real.log z) + c2 ≤ M →
    ∃ m ≤ M, c * Real.log z / (M + 1) ≤
      ∑ A ∈ (((Finset.range (z + 1)).filter Nat.Prime) \ E).powersetCard m,
        ∏ p ∈ A, (1 : ℝ) / p

end WE14Tau

namespace E122H4

open Finset Real

/-- **H4 holds.** Constants: `c = e^{−(C₂+2)}/(2e²)`, `c1 = 1`, `c2 = C₂ + 1` (`C₂` = Mertens' constant),
`m = ⌊Σ 1/p⌋`. -/
theorem H4_ESym_holds : WE14Tau.H4_ESym := by
  unfold WE14Tau.H4_ESym
  set C2 := OMALib.Mertens.mertens2Const with hC2
  have hC2nn : 0 ≤ C2 := by
    have h := OMALib.Mertens.abs_sum_inv_sub_log_log_le 2 le_rfl
    exact le_trans (abs_nonneg _) h
  set T : ℝ := 4 + C2 with hT
  refine ⟨exp (-(C2 + 2)) / (2 * exp 2), by positivity, 1, C2 + 1,
    ⌈exp (exp T)⌉₊ + 2, ?_⟩
  intro z hz E hE M hM
  -- sizes
  have hzR : exp (exp T) ≤ (z : ℝ) := by
    have h1 : exp (exp T) ≤ (⌈exp (exp T)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈exp (exp T)⌉₊ : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : ⌈exp (exp T)⌉₊ ≤ z)
    linarith
  have hz2 : (2 : ℝ) ≤ z := by
    have h1 : (1 : ℝ) + exp T ≤ exp (exp T) := by
      have := Real.add_one_le_exp (exp T); linarith
    have h2 : (1 : ℝ) ≤ exp T := Real.one_le_exp (by positivity)
    linarith
  have hlogz : exp T ≤ Real.log z := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact hzR
  have hlogzpos : 0 < Real.log z := lt_of_lt_of_le (Real.exp_pos T) hlogz
  have hLL : T ≤ Real.log (Real.log z) := by
    rw [Real.le_log_iff_exp_le hlogzpos]
    exact hlogz
  -- the prime set
  set Pr := (Nat.primesLE ⌊(z : ℝ)⌋₊).filter (fun p => p ∉ E) with hPr
  rw [primes_sdiff_eq z E]
  have hprime : ∀ p ∈ Pr, p.Prime := by
    intro p hp
    have := (mem_filter.mp hp).1
    simp only [Nat.primesLE, Nat.primesBelow, mem_filter] at this
    exact this.2
  have h2le : ∀ p ∈ Pr, 2 ≤ p := fun p hp => (hprime p hp).two_le
  set S1 := ∑ p ∈ Pr, (1 : ℝ) / p with hS1
  have hlo : Real.log (Real.log z) - C2 - 2 ≤ S1 := sum_inv_primes_excl_ge z hz2 E 2 hE
  have hhi : S1 ≤ Real.log (Real.log z) + C2 := sum_inv_primes_excl_le z hz2 E
  have hS2 : 2 ≤ S1 := by linarith
  have hS1pos : 0 < S1 := by linarith
  have hmain := e_floor_ge Pr h2le hS2
  refine ⟨⌊S1⌋₊, ?_, ?_⟩
  · -- `⌊S1⌋ ≤ M`
    have h1 : (⌊S1⌋₊ : ℝ) ≤ S1 := Nat.floor_le hS1pos.le
    have h2 : (⌊S1⌋₊ : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast h2
  · -- the bound
    have hexp_lo : Real.log z * exp (-(C2 + 2)) ≤ exp S1 := by
      have e1 : Real.log z * exp (-(C2 + 2)) = exp (Real.log (Real.log z) - C2 - 2) := by
        rw [show Real.log (Real.log z) - C2 - 2 = Real.log (Real.log z) + (-(C2 + 2)) by ring,
          Real.exp_add, Real.exp_log hlogzpos]
      rw [e1]
      exact Real.exp_le_exp.mpr hlo
    have hsq : √S1 ≤ (M : ℝ) + 1 := by
      have h1 : √S1 ≤ S1 := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      linarith
    have hsq0 : 0 < √S1 := Real.sqrt_pos.mpr hS1pos
    have hM0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hgoal : exp (-(C2 + 2)) / (2 * exp 2) * Real.log z / ((M : ℝ) + 1) ≤
        exp S1 / (2 * exp 2 * √S1) := by
      rw [div_le_div_iff₀ hM0 (by positivity)]
      have e2 : exp (-(C2 + 2)) / (2 * exp 2) * Real.log z * (2 * exp 2 * √S1) =
          (Real.log z * exp (-(C2 + 2))) * √S1 := by
        field_simp
      rw [e2]
      exact mul_le_mul hexp_lo hsq hsq0.le (by positivity)
    have hfin := le_trans hgoal hmain
    unfold e at hfin
    exact hfin

end E122H4


/-! ## The random design (GlueDesign) -/

namespace WE14Tau

open Finset Real Filter ArithmeticFunction
open scoped Classical
open OMA.S_erdos_122

/-- the pool: the primes in `(2Y, 5Y]`. -/
def pool (Y : ℕ) : Finset ℕ := (Finset.Ioc (2 * Y) (5 * Y)).filter Nat.Prime

/-- `e = ∑_{s} 1/s` over products `s` of `m` distinct primes `≤ z` outside the pool. -/
noncomputable def esum (Y z m : ℕ) : ℝ :=
  ∑ A ∈ (((Finset.range (z + 1)).filter Nat.Prime) \ pool Y).powersetCard m, ∏ p ∈ A, (1 : ℝ) / p

/-- number of forced pool primes: candidates `j = 2^K − i` (`K0 ≤ K < K0 + W`, `1 ≤ i ≤ h − 1`), each with
`K − (m+1)` pool primes. -/
def nD (h W K0 m : ℕ) : ℕ := (h - 1) * ∑ K ∈ Finset.Ico K0 (K0 + W), (K - (m + 1))

/-- deterministic bound for the product `P` of all forced primes. -/
def Pmax (h W K0 Y m : ℕ) : ℕ := (5 * Y) ^ nD h W K0 m

/-- the finite conditions under which the design works at the base point `x`. -/
def DesignOK (X1 x h W K0 Y z m Mb : ℕ) : Prop :=
  2 ≤ x ∧ 2 ≤ h ∧ 2 * h ≤ 2 ^ K0 ∧ m + 1 ≤ K0 ∧ 2 ^ (K0 + W) ≤ 2 * Y ∧ 1 ≤ Mb ∧
    nD h W K0 m * Mb ≤ (pool Y).card ∧
    Pmax h W K0 Y m ^ 7 * z ^ m * (X1 + z + 5 * Y + 10) ≤ x

/-- the guaranteed count: `(h − 1) · W` candidates, each hit with averaged rate at least `e/(5 log 6x) − R`. -/
noncomputable def Vlow (C0 : ℝ) (x h W K0 Y z m Mb : ℕ) : ℝ :=
  let ℓ := Real.log (6 * (x : ℝ))
  ((h : ℝ) - 1) * W * (esum Y z m / (5 * ℓ) -
    C0 * ((5 / 2 : ℝ) ^ (K0 + W - (m + 1)) * ℓ ^ 3 * esum Y z m / Mb +
      (z : ℝ) ^ m * (Pmax h W K0 Y m : ℝ) ^ 2 * ℓ ^ 3 / Real.sqrt x))

/-- **Glue A (design, CRT, windows, first moment), one `x` at a time.** Given H3, there are constants such that
whenever the finite conditions hold, some `u ∈ [x, 6x]` has `count τ u h ≥ Vlow`. -/
def GlueDesign : Prop :=
  H3_BVavg → ∃ C0 > (0:ℝ), ∃ X1 : ℕ, ∀ x h W K0 Y z m Mb : ℕ,
    DesignOK X1 x h W K0 Y z m Mb →
    ∃ u : ℕ, x ≤ u ∧ u ≤ 6 * x ∧
      Vlow C0 x h W K0 Y z m Mb ≤ (count (fun n : ℕ => n.divisors.card) u h : ℝ)


/-- **Glue B (parameters).** Given H4, for all constants and all `A, C ≥ 1` there are arbitrarily large `x`
with parameters satisfying the finite conditions, `Vlow ≥ C h` and `h ≥ A (log 6x)^{log 2}`. -/
def GlueParams : Prop :=
  H4_ESym → ∀ C0 : ℝ, 0 < C0 → ∀ X1 : ℕ, ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → ∀ N : ℕ,
    ∃ x h W K0 Y z m Mb : ℕ, N ≤ x ∧ DesignOK X1 x h W K0 Y z m Mb ∧
      C * h ≤ Vlow C0 x h W K0 Y z m Mb ∧
      A * Real.log (6 * (x : ℝ)) ^ Real.log 2 ≤ h

/-- τ of a product of distinct primes. -/
lemma card_divisors_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).divisors.card = 2 ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hTa : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hpa : a.Prime := hT a (Finset.mem_insert_self a T)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hcop : Nat.Coprime a (∏ p ∈ T, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hpa (hTa p hp)).mpr (fun h => ha (h ▸ hp))
    rw [Nat.Coprime.card_divisors_mul hcop, ih hTa, hpa.divisors,
      Finset.card_pair hpa.one_lt.ne, pow_succ]
    ring

/-- a finite set of counted `n` bounds `count` from below. -/
lemma le_count_of_finset (f : ℕ → ℕ) (u : ℕ) (h : ℝ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n ∧ (u : ℝ) < ((n + f n : ℕ) : ℝ) ∧ ((n + f n : ℕ) : ℝ) < (u : ℝ) + h) :
    S.card ≤ count f u h := by
  set Z := {n : ℕ | 0 < n ∧ (u : ℝ) < ((n + f n : ℕ) : ℝ) ∧ ((n + f n : ℕ) : ℝ) < (u : ℝ) + h}
  have hfin : Z.Finite := by
    apply (Set.finite_Iio ⌈(u : ℝ) + h⌉₊).subset
    intro n hn
    simp only [Z, Set.mem_setOf_eq] at hn
    simp only [Set.mem_Iio]
    rw [Nat.lt_ceil]
    have : (n : ℝ) ≤ ((n + f n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n (f n)
    linarith [hn.2.2]
  have hsub : (S : Set ℕ) ⊆ Z := fun n hn => hS n hn
  calc S.card = (S : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ Z.ncard := Set.ncard_le_ncard hsub hfin

/-- at most `5x/P + 1` integers of a residue class mod `P` lie in `[x, 6x]`. -/
lemma card_modEq_Icc_mul_le (x P r : ℕ) (hP : 0 < P) :
    ((Icc x (6 * x)).filter (fun u => u ≡ r [MOD P])).card * P ≤ 5 * x + P := by
  set U := (Icc x (6 * x)).filter (fun u => u ≡ r [MOD P])
  have hmap : ∀ u ∈ U, (u - x) / P ∈ range (5 * x / P + 1) := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (by omega)
  have hinj : Set.InjOn (fun u => (u - x) / P) U := by
    intro u hu v hv huv
    simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hu hv
    simp only at huv
    have hm : u ≡ v [MOD P] := hu.2.trans hv.2.symm
    have h1 := Nat.div_add_mod (u - x) P
    have h2 := Nat.div_add_mod (v - x) P
    have hmod : (u - x) % P = (v - x) % P := by
      have : u - x ≡ v - x [MOD P] := by
        have hu' : u = (u - x) + x := by omega
        have hv' : v = (v - x) + x := by omega
        rw [hu', hv'] at hm
        exact Nat.ModEq.add_right_cancel' x hm
      exact this
    have huv' : u - x = v - x := by
      calc u - x = P * ((u - x) / P) + (u - x) % P := h1.symm
        _ = P * ((v - x) / P) + (v - x) % P := by rw [huv, hmod]
        _ = v - x := h2
    omega
  have hcard : U.card ≤ 5 * x / P + 1 := by
    have := Finset.card_le_card_of_injOn _ hmap hinj
    simpa using this
  calc U.card * P ≤ (5 * x / P + 1) * P := Nat.mul_le_mul_right _ hcard
    _ = 5 * x / P * P + P := by ring
    _ ≤ 5 * x + P := by have := Nat.div_mul_le_self (5 * x) P; omega

/-- CRT with a solution in `(x, x + 2P)`, for distinct prime moduli. -/
lemma crt_exists {ι : Type*} (S : Finset ι) (m a : ι → ℕ) (hm : ∀ i ∈ S, (m i).Prime)
    (hinj : Set.InjOn m S) (x : ℕ) :
    ∃ r, x < r ∧ r < x + 2 * ∏ i ∈ S, m i ∧ ∀ i ∈ S, r ≡ a i [MOD m i] := by
  have hs : ∀ i ∈ S, m i ≠ 0 := fun i hi => (hm i hi).ne_zero
  have pp : Set.Pairwise (S : Set ι) (Function.onFun Nat.Coprime m) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (hm i hi) (hm j hj)).mpr (fun h => hij (hinj hi hj h))
  obtain ⟨r0, hr0⟩ := Nat.chineseRemainderOfFinset a m S hs pp
  set P := ∏ i ∈ S, m i with hPdef
  have hP : 0 < P := Finset.prod_pos (fun i hi => (hm i hi).pos)
  refine ⟨r0 % P + P * (x / P + 1), ?_, ?_, ?_⟩
  · have := Nat.lt_div_mul_add (a := x) hP
    nlinarith [Nat.zero_le (r0 % P)]
  · have h1 := Nat.mod_lt r0 hP
    have h2 := Nat.div_mul_le_self x P
    nlinarith
  · intro i hi
    have hdvd : m i ∣ P := Finset.dvd_prod_of_mem m hi
    have h1 : r0 % P + P * (x / P + 1) ≡ r0 [MOD P] := by
      calc r0 % P + P * (x / P + 1) ≡ r0 % P + 0 [MOD P] :=
            Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right P _))
        _ = r0 % P := by ring
        _ ≡ r0 [MOD P] := Nat.mod_modEq r0 P
    exact (Nat.ModEq.of_dvd hdvd h1).trans (hr0 i hi)

/-- T6 (random design): `d > 1` divides the product of the chosen primes over a block `G` for at
most a fraction `1/M` of all designs `σ : S → Fin M`. -/
lemma card_dvd_design_le {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (q : S × Fin M → ℕ) (hinj : Function.Injective q) (hpr : ∀ t, (q t).Prime)
    (G : Finset S) (d : ℕ) (hd : 1 < d) :
    M * ((univ.filter (fun σ : S → Fin M => d ∣ ∏ t ∈ G, q (t, σ t))).card) ≤
      Fintype.card (S → Fin M) := by
  set p := d.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ d := Nat.minFac_dvd d
  by_cases hex : ∃ t0 : S × Fin M, q t0 = p
  · obtain ⟨⟨a0, k0⟩, hq0⟩ := hex
    have hsub : univ.filter (fun σ : S → Fin M => d ∣ ∏ t ∈ G, q (t, σ t)) ⊆
        univ.filter (fun σ : S → Fin M => σ a0 = k0) := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : p ∣ ∏ t ∈ G, q (t, σ t) := hpd.trans hσ.2
      obtain ⟨t, _, ht⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h1
      have h2 : p = q (t, σ t) := (Nat.prime_dvd_prime_iff_eq hpp (hpr _)).mp ht
      have h3 : q (a0, k0) = q (t, σ t) := hq0.trans h2
      have h4 := hinj h3
      simp only [Prod.mk.injEq] at h4
      rw [h4.1]; exact h4.2.symm
    have hcard : (univ.filter (fun σ : S → Fin M => σ a0 = k0)).card = M ^ (Fintype.card S - 1) := by
      have := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset (Fin M)) a0
        (Finset.mem_univ k0)
      rw [Fintype.piFinset_univ] at this
      simpa using this
    have hS : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨a0⟩
    calc M * (univ.filter (fun σ : S → Fin M => d ∣ ∏ t ∈ G, q (t, σ t))).card
        ≤ M * (univ.filter (fun σ : S → Fin M => σ a0 = k0)).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ = M ^ Fintype.card S := by
          rw [hcard, ← pow_succ']; congr 1; omega
      _ = Fintype.card (S → Fin M) := by simp
  · have hempty : univ.filter (fun σ : S → Fin M => d ∣ ∏ t ∈ G, q (t, σ t)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro σ _ hσ
      have h1 : p ∣ ∏ t ∈ G, q (t, σ t) := hpd.trans hσ
      obtain ⟨t, _, ht⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h1
      exact hex ⟨(t, σ t), ((Nat.prime_dvd_prime_iff_eq hpp (hpr _)).mp ht).symm⟩
    rw [hempty]; simp

/-- a residue `b` with `s·b ≡ a (mod D)`, coprime to `D`. -/
lemma resid_exists (a s D : ℕ) (hD : 0 < D) (ha : Nat.Coprime a D) (hs : Nat.Coprime s D) :
    ∃ b, Nat.Coprime b D ∧ ∀ p, p ≡ b [MOD D] → s * p ≡ a [MOD D] := by
  haveI : NeZero D := ⟨hD.ne'⟩
  let us : (ZMod D)ˣ := ZMod.unitOfCoprime s hs
  let ua : (ZMod D)ˣ := ZMod.unitOfCoprime a ha
  refine ⟨((ua * us⁻¹ : (ZMod D)ˣ) : ZMod D).val, ?_, ?_⟩
  · have hu : IsUnit ((((ua * us⁻¹ : (ZMod D)ˣ) : ZMod D).val : ℕ) : ZMod D) := by
      rw [ZMod.natCast_zmod_val]; exact Units.isUnit _
    exact (ZMod.isUnit_iff_coprime _ D).mp hu
  · intro p hp
    rw [← ZMod.natCast_eq_natCast_iff] at hp ⊢
    rw [ZMod.natCast_zmod_val] at hp
    push_cast
    rw [hp]
    have hs' : (s : ZMod D) = (us : ZMod D) := rfl
    have ha' : (a : ZMod D) = (ua : ZMod D) := rfl
    rw [hs', ha', Units.val_mul, ← mul_assoc, mul_comm (us : ZMod D), mul_assoc,
      Units.mul_inv, mul_one]

/-- products of finite sets of primes determine the set. -/
lemma prod_primes_inj {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (h : ∏ p ∈ A, p = ∏ p ∈ B, p) : A = B := by
  rw [← Nat.primeFactors_prod hA, ← Nat.primeFactors_prod hB, h]


/-- the hit is in the CRT class: `u = Q·s·p + j ≡ r (mod Q·D)` when `r = Q·a + j` and `s·p ≡ a (mod D)`. -/
lemma hit_modEq (Q D s p a j r : ℕ) (hr : r = Q * a + j) (h : s * p ≡ a [MOD D]) :
    Q * s * p + j ≡ r [MOD Q * D] := by
  have h1 := Nat.ModEq.mul_left' Q h
  rw [hr, show Q * s * p = Q * (s * p) by ring]
  exact Nat.ModEq.add_right j h1

/-- τ of `∏B · ∏A · p` for disjoint prime sets `B`, `A` and a new prime `p`. -/
lemma hit_tau (B A : Finset ℕ) (p : ℕ) (hB : ∀ q ∈ B, q.Prime) (hA : ∀ q ∈ A, q.Prime)
    (hp : p.Prime) (hBA : Disjoint B A) (hpB : p ∉ B) (hpA : p ∉ A)
    (card_divisors_prod_primes : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) →
      (∏ q ∈ T, q).divisors.card = 2 ^ T.card) :
    ((∏ q ∈ B, q) * (∏ q ∈ A, q) * p).divisors.card = 2 ^ (B.card + A.card + 1) := by
  have hpBA : p ∉ B ∪ A := by
    rw [Finset.mem_union]; tauto
  have heq : (∏ q ∈ B, q) * (∏ q ∈ A, q) * p = ∏ q ∈ insert p (B ∪ A), q := by
    rw [Finset.prod_insert hpBA, Finset.prod_union hBA]; ring
  have hcard : (insert p (B ∪ A)).card = B.card + A.card + 1 := by
    rw [Finset.card_insert_of_notMem hpBA, Finset.card_union_of_disjoint hBA]
  rw [heq, card_divisors_prod_primes _ ?_, hcard]
  intro q hq
  rw [Finset.mem_insert, Finset.mem_union] at hq
  rcases hq with rfl | hq | hq
  · exact hp
  · exact hB q hq
  · exact hA q hq

/-- window arithmetic: `n = u − j` with `τ(n) = 2^K = j + i`, `1 ≤ i ≤ h − 1`, is counted at `u`. -/
lemma window_ok (f : ℕ → ℕ) (u j i K : ℕ) (h : ℕ) (hju : j < u) (hK : j + i = 2 ^ K)
    (hi1 : 1 ≤ i) (hih : i + 1 ≤ h) (hf : f (u - j) = 2 ^ K) :
    0 < u - j ∧ (u : ℝ) < ((u - j + f (u - j) : ℕ) : ℝ) ∧
      ((u - j + f (u - j) : ℕ) : ℝ) < (u : ℝ) + (h : ℝ) := by
  have e : u - j + f (u - j) = u + i := by rw [hf]; omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [e]; push_cast; have : (1:ℝ) ≤ i := by exact_mod_cast hi1
    linarith
  · rw [e]; push_cast; have : (i:ℝ) + 1 ≤ h := by exact_mod_cast hih
    linarith

/-- per-(c, A) rate bound from the H3 inequality for the family of designs. -/
lemma per_cA {ι : Type*} [Fintype ι] (Q D P N X : ι → ℕ) (x PM Y sc s XM : ℕ) (Cb η : ℝ)
    (hx : 2 ≤ x) (hY : 1 ≤ Y) (hs : 1 ≤ s) (hPM : 1 ≤ PM) (hPM4 : PM ≤ 4 * x) (hCb : 0 ≤ Cb)
    (hη : 0 ≤ η) (hPQD : ∀ σ, P σ = Q σ * D σ) (hPle : ∀ σ, P σ ≤ PM) (hD : ∀ σ, 0 < D σ)
    (hQlo : ∀ σ, (2 * Y) ^ sc ≤ Q σ) (hQhi : ∀ σ, Q σ ≤ (5 * Y) ^ sc) (h5Y : (5 * Y) ^ sc ≤ PM)
    (hX : ∀ σ, X σ = (x + 2 * PM) / (Q σ * s) + 1) (hXM : XM = (x + 2 * PM) / ((2 * Y) ^ sc * s) + 1)
    (h5X : ∀ σ, 5 * X σ ≤ 6 * x) (hXM6 : XM ≤ 6 * x)
    (hH3 : ∑ σ, (Q σ : ℝ) * (X σ : ℝ) - ∑ σ, (Q σ : ℝ) * ((D σ).totient : ℝ) * (N σ : ℝ) *
        Real.log (5 * X σ) ≤
      Cb * ((5 * Y) ^ sc : ℕ) * Fintype.card ι *
        (η * Real.log XM ^ 3 * XM + PM * Real.sqrt XM * Real.log XM)) :
    (Fintype.card ι : ℝ) / ((5 * x + PM) * Real.log (6 * x)) *
        ((x + 2 * PM : ℝ) / s - (Cb * η * Real.log (6 * x) ^ 3 *
          ((5 / 2 : ℝ) ^ sc * (x + 2 * PM) / s + PM) +
          Cb * (PM : ℝ) ^ 2 * Real.sqrt (6 * x) * Real.log (6 * x))) ≤
      ∑ σ, (P σ : ℝ) / (5 * x + P σ) * (N σ : ℝ) := by
  set ℓ := Real.log (6 * (x : ℝ)) with hℓ
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hPMR : (1 : ℝ) ≤ PM := by exact_mod_cast hPM
  have hden : 0 < (5 * (x : ℝ) + PM) * ℓ := by positivity
  set n := (Fintype.card ι : ℝ) with hn
  -- (**) per design
  have hstar : ∀ σ, (Q σ : ℝ) * ((D σ).totient : ℝ) * (N σ : ℝ) * Real.log (5 * X σ) /
      ((5 * x + PM) * ℓ) ≤ (P σ : ℝ) / (5 * x + P σ) * (N σ : ℝ) := by
    intro σ
    have hXσ1 : 1 ≤ X σ := by rw [hX σ]; exact Nat.le_add_left 1 _
    have hXσR : (1 : ℝ) ≤ X σ := by exact_mod_cast hXσ1
    have h5XR : (5 : ℝ) * X σ ≤ 6 * x := by exact_mod_cast h5X σ
    have hl5 : Real.log (5 * (X σ : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) h5XR
    have hl50 : 0 ≤ Real.log (5 * (X σ : ℝ)) := Real.log_nonneg (by linarith)
    have hφ : ((D σ).totient : ℝ) ≤ D σ := by exact_mod_cast Nat.totient_le _
    have hP : (P σ : ℝ) = Q σ * D σ := by rw [hPQD σ]; push_cast; ring
    have hPleR : (P σ : ℝ) ≤ PM := by exact_mod_cast hPle σ
    have hQ0 : (0 : ℝ) ≤ Q σ := Nat.cast_nonneg _
    have hN0 : (0 : ℝ) ≤ N σ := Nat.cast_nonneg _
    have hP0 : (0 : ℝ) ≤ P σ := Nat.cast_nonneg _
    have hd1 : 0 < 5 * (x : ℝ) + P σ := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hden hd1]
    -- Q φ N log5X (5x + P) ≤ P N (5x+PM) ℓ
    have h1 : (Q σ : ℝ) * ((D σ).totient : ℝ) * (N σ : ℝ) * Real.log (5 * X σ) ≤
        (Q σ : ℝ) * D σ * N σ * ℓ := by
      have := mul_le_mul hφ hl5 hl50 (Nat.cast_nonneg _)
      have h2 : (Q σ : ℝ) * N σ * (((D σ).totient : ℝ) * Real.log (5 * X σ)) ≤
          (Q σ : ℝ) * N σ * ((D σ : ℝ) * ℓ) := mul_le_mul_of_nonneg_left this (mul_nonneg hQ0 hN0)
      nlinarith [h2]
    have h3 : 5 * (x : ℝ) + P σ ≤ 5 * x + PM := by linarith
    have h4 : (0 : ℝ) ≤ (Q σ : ℝ) * D σ * N σ * ℓ := by positivity
    calc (Q σ : ℝ) * ((D σ).totient : ℝ) * (N σ : ℝ) * Real.log (5 * X σ) * (5 * x + P σ)
        ≤ (Q σ : ℝ) * D σ * N σ * ℓ * (5 * x + PM) :=
          mul_le_mul h1 h3 (by positivity) h4
      _ = (P σ : ℝ) * N σ * ((5 * x + PM) * ℓ) := by rw [hP]; ring
  -- (***) main term
  set T : ℝ := (x : ℝ) + 2 * PM with hT
  have hT0 : 0 < T := by positivity
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hmainσ : ∀ σ, T / s ≤ (Q σ : ℝ) * (X σ : ℝ) := by
    intro σ
    have hQs : 0 < Q σ * s := by
      have : 0 < (2 * Y) ^ sc := by positivity
      exact Nat.mul_pos (lt_of_lt_of_le this (hQlo σ)) (by omega)
    have hlt := Nat.lt_div_mul_add (a := x + 2 * PM) hQs
    have hlt' : ((x + 2 * PM : ℕ) : ℝ) < ((x + 2 * PM) / (Q σ * s) * (Q σ * s) + Q σ * s : ℕ) := by
      exact_mod_cast hlt
    push_cast at hlt'
    rw [hX σ]; push_cast
    rw [div_le_iff₀ (by linarith)]
    have e : ((Q σ : ℝ) * (((x + 2 * PM) / (Q σ * s) : ℕ) + 1)) * s =
        (((x + 2 * PM) / (Q σ * s) : ℕ) : ℝ) * ((Q σ : ℝ) * s) + (Q σ : ℝ) * s := by ring
    rw [e]; linarith
  have hmain : n * (T / s) ≤ ∑ σ, (Q σ : ℝ) * (X σ : ℝ) := by
    rw [hn, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun σ _ => hmainσ σ)
  -- error term
  have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY2 : (0 : ℝ) < 2 * Y := by linarith
  have hXMR : (XM : ℝ) ≤ T / ((2 * Y : ℝ) ^ sc * s) + 1 := by
    rw [hXM]; push_cast
    have := Nat.cast_div_le (m := x + 2 * PM) (n := (2 * Y) ^ sc * s) (α := ℝ)
    push_cast at this
    linarith
  have hXM1 : (1 : ℝ) ≤ XM := by
    have : 1 ≤ XM := by rw [hXM]; exact Nat.le_add_left 1 _
    exact_mod_cast this
  have hXM6R : (XM : ℝ) ≤ 6 * x := by exact_mod_cast hXM6
  have hlXM : Real.log XM ≤ ℓ := Real.log_le_log (by linarith) hXM6R
  have hlXM0 : 0 ≤ Real.log XM := Real.log_nonneg hXM1
  have hsqXM : Real.sqrt XM ≤ Real.sqrt (6 * x) := Real.sqrt_le_sqrt hXM6R
  have h5Ysc : (((5 * Y) ^ sc : ℕ) : ℝ) * (T / ((2 * Y : ℝ) ^ sc * s)) = (5 / 2 : ℝ) ^ sc * T / s := by
    have h2Y : (2 * (Y:ℝ)) ^ sc ≠ 0 := pow_ne_zero _ hY2.ne'
    have e : (((5 * Y) ^ sc : ℕ) : ℝ) = (5 / 2 : ℝ) ^ sc * (2 * Y) ^ sc := by
      push_cast; rw [← mul_pow]; congr 1; ring
    rw [e, mul_assoc, mul_div_assoc', mul_div_mul_left _ _ h2Y, mul_div_assoc']
  have h5YPM : (((5 * Y) ^ sc : ℕ) : ℝ) ≤ PM := by exact_mod_cast h5Y
  have h5Y0 : (0 : ℝ) ≤ (((5 * Y) ^ sc : ℕ) : ℝ) := Nat.cast_nonneg _
  have herr : Cb * ((5 * Y) ^ sc : ℕ) * (η * Real.log XM ^ 3 * XM + PM * Real.sqrt XM * Real.log XM) ≤
      Cb * η * ℓ ^ 3 * ((5 / 2 : ℝ) ^ sc * T / s + PM) + Cb * (PM : ℝ) ^ 2 * Real.sqrt (6 * x) * ℓ := by
    have hA : (((5 * Y) ^ sc : ℕ) : ℝ) * XM ≤ (5 / 2 : ℝ) ^ sc * T / s + PM := by
      calc (((5 * Y) ^ sc : ℕ) : ℝ) * XM ≤ (((5 * Y) ^ sc : ℕ) : ℝ) * (T / ((2 * Y : ℝ) ^ sc * s) + 1) :=
            mul_le_mul_of_nonneg_left hXMR h5Y0
        _ = (5 / 2 : ℝ) ^ sc * T / s + (((5 * Y) ^ sc : ℕ) : ℝ) := by rw [mul_add, h5Ysc, mul_one]
        _ ≤ _ := by linarith
    have hl3 : Real.log XM ^ 3 ≤ ℓ ^ 3 := pow_le_pow_left₀ hlXM0 hlXM 3
    have hB1 : (((5 * Y) ^ sc : ℕ) : ℝ) * (η * Real.log XM ^ 3 * XM) ≤
        η * ℓ ^ 3 * ((5 / 2 : ℝ) ^ sc * T / s + PM) := by
      have : (((5 * Y) ^ sc : ℕ) : ℝ) * (η * Real.log XM ^ 3 * XM) =
          η * Real.log XM ^ 3 * ((((5 * Y) ^ sc : ℕ) : ℝ) * XM) := by ring
      rw [this]
      apply mul_le_mul (mul_le_mul_of_nonneg_left hl3 hη) hA (by positivity) (by positivity)
    have hB2 : (((5 * Y) ^ sc : ℕ) : ℝ) * (PM * Real.sqrt XM * Real.log XM) ≤
        (PM : ℝ) ^ 2 * Real.sqrt (6 * x) * ℓ := by
      have : (PM : ℝ) ^ 2 * Real.sqrt (6 * x) * ℓ = (PM : ℝ) * (PM * Real.sqrt (6 * x) * ℓ) := by ring
      rw [this]
      apply mul_le_mul h5YPM _ (by positivity) (by positivity)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hsqXM (by positivity)) hlXM hlXM0 (by positivity)
    have := add_le_add (mul_le_mul_of_nonneg_left hB1 hCb) (mul_le_mul_of_nonneg_left hB2 hCb)
    nlinarith [this]
  -- assemble
  have hsum_star : (∑ σ, (Q σ : ℝ) * ((D σ).totient : ℝ) * (N σ : ℝ) * Real.log (5 * X σ)) /
      ((5 * x + PM) * ℓ) ≤ ∑ σ, (P σ : ℝ) / (5 * x + P σ) * (N σ : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun σ _ => hstar σ)
  refine le_trans ?_ hsum_star
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hden]
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left herr hn0
  have e1 : Cb * (((5 * Y) ^ sc : ℕ) : ℝ) * n *
      (η * Real.log XM ^ 3 * XM + PM * Real.sqrt XM * Real.log XM) =
      n * (Cb * (((5 * Y) ^ sc : ℕ) : ℝ) * (η * Real.log XM ^ 3 * XM + PM * Real.sqrt XM * Real.log XM)) := by
    ring
  rw [e1] at hH3
  have e2 : n * (T / s - (Cb * η * ℓ ^ 3 * ((5 / 2 : ℝ) ^ sc * T / s + PM) +
      Cb * (PM : ℝ) ^ 2 * Real.sqrt (6 * x) * ℓ)) = n * (T / s) - n * (Cb * η * ℓ ^ 3 *
        ((5 / 2 : ℝ) ^ sc * T / s + PM) + Cb * (PM : ℝ) ^ 2 * Real.sqrt (6 * x) * ℓ) := by ring
  rw [e2]
  linarith [hmain, hH3, this]


/-! ## part 3: the final rate algebra, design facts, and the GlueDesign theorem -/

/-- the summed per-candidate rate is at least `e/(5ℓ) − C0·R`. -/
lemma rate_final (n e ℓ Cb Mb q qM PM Sc Zm x : ℝ) (hn : 0 ≤ n) (he : 0 ≤ e) (hℓ : 1 ≤ ℓ)
    (hCb : 0 ≤ Cb) (hMb : 1 ≤ Mb) (hq0 : 0 ≤ q) (hq : q ≤ qM) (hPM : 1 ≤ PM) (hPM4 : PM ≤ 4 * x)
    (hSc0 : 0 ≤ Sc) (hSc : Sc ≤ Zm) (hx : 2 ≤ x) :
    n * (e / (5 * ℓ) - 2 * Cb * (qM * ℓ ^ 3 * e / Mb + Zm * PM ^ 2 * ℓ ^ 3 / Real.sqrt x)) ≤
      n / ((5 * x + PM) * ℓ) * ((x + 2 * PM) * e -
        (Cb * (1 / Mb) * ℓ ^ 3 * (q * (x + 2 * PM) * e + Sc * PM) +
          Sc * (Cb * PM ^ 2 * Real.sqrt (6 * x) * ℓ))) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hD5 : 0 < 5 * x + PM := by linarith
  have hD : 0 < (5 * x + PM) * ℓ := by positivity
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hMb0 : 0 < Mb := by linarith
  have hT : x + 2 * PM ≤ 5 * x + PM := by linarith
  have hT0 : 0 < x + 2 * PM := by linarith
  have hℓ23 : ℓ ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ hℓ (by norm_num)
  have hℓ3 : 1 ≤ ℓ ^ 3 := one_le_pow₀ hℓ
  have hPM2 : PM ≤ PM ^ 2 := by nlinarith
  -- √x ≤ 5x + PM and √(6x)·√x ≤ 5x + PM
  have hsx1 : Real.sqrt x ≤ 5 * x + PM := by
    have := Real.sqrt_le_sqrt (show x ≤ x ^ 2 by nlinarith)
    rw [Real.sqrt_sq (by linarith)] at this; linarith
  have hs6 : Real.sqrt (6 * x) * Real.sqrt x ≤ 5 * x + PM := by
    rw [← Real.sqrt_mul (by linarith : (0:ℝ) ≤ 6 * x), show 6 * x * x = 6 * x ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
    have : Real.sqrt 6 ≤ 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  -- main term
  have hmain : e / (5 * ℓ) ≤ (x + 2 * PM) * e / ((5 * x + PM) * ℓ) := by
    rw [div_le_div_iff₀ (by positivity) hD]
    have : (5 * x + PM) ≤ 5 * (x + 2 * PM) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg he hℓ0.le)]
  -- error terms
  have ha : Cb * (1 / Mb) * ℓ ^ 3 * (q * (x + 2 * PM) * e) / ((5 * x + PM) * ℓ) ≤
      Cb * (qM * ℓ ^ 3 * e / Mb) := by
    rw [div_le_iff₀ hD]
    have h1 : q * (x + 2 * PM) ≤ qM * ((5 * x + PM) * ℓ) := by
      apply mul_le_mul hq _ hT0.le (by linarith)
      nlinarith
    have e1 : Cb * (1 / Mb) * ℓ ^ 3 * (q * (x + 2 * PM) * e) =
        (Cb * ℓ ^ 3 * e / Mb) * (q * (x + 2 * PM)) := by field_simp
    have e2 : Cb * (qM * ℓ ^ 3 * e / Mb) * ((5 * x + PM) * ℓ) =
        (Cb * ℓ ^ 3 * e / Mb) * (qM * ((5 * x + PM) * ℓ)) := by field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hb : Cb * (1 / Mb) * ℓ ^ 3 * (Sc * PM) / ((5 * x + PM) * ℓ) ≤
      Cb * (Zm * PM ^ 2 * ℓ ^ 3 / Real.sqrt x) := by
    rw [div_le_iff₀ hD]
    have h1 : (1 / Mb) * ℓ ^ 3 * (Sc * PM) ≤ ℓ ^ 3 * (Zm * PM ^ 2) := by
      have : 1 / Mb ≤ 1 := by rw [div_le_one hMb0]; exact hMb
      have h2 : Sc * PM ≤ Zm * PM ^ 2 := mul_le_mul hSc hPM2 (by linarith) (by linarith)
      calc (1 / Mb) * ℓ ^ 3 * (Sc * PM) ≤ 1 * ℓ ^ 3 * (Zm * PM ^ 2) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right this (by positivity)) h2
              (by positivity) (by positivity)
        _ = ℓ ^ 3 * (Zm * PM ^ 2) := by ring
    have h3 : ℓ ^ 3 * (Zm * PM ^ 2) ≤ Zm * PM ^ 2 * ℓ ^ 3 / Real.sqrt x * ((5 * x + PM) * ℓ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsx]
      have hZm0 : 0 ≤ Zm := le_trans hSc0 hSc
      have hZ : 0 ≤ Zm * PM ^ 2 * ℓ ^ 3 := by positivity
      have : Real.sqrt x ≤ (5 * x + PM) * ℓ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hZ]
    calc Cb * (1 / Mb) * ℓ ^ 3 * (Sc * PM) = Cb * ((1 / Mb) * ℓ ^ 3 * (Sc * PM)) := by ring
      _ ≤ Cb * (ℓ ^ 3 * (Zm * PM ^ 2)) := mul_le_mul_of_nonneg_left h1 hCb
      _ ≤ Cb * (Zm * PM ^ 2 * ℓ ^ 3 / Real.sqrt x * ((5 * x + PM) * ℓ)) :=
          mul_le_mul_of_nonneg_left h3 hCb
      _ = _ := by ring
  have hc : Sc * (Cb * PM ^ 2 * Real.sqrt (6 * x) * ℓ) / ((5 * x + PM) * ℓ) ≤
      Cb * (Zm * PM ^ 2 * ℓ ^ 3 / Real.sqrt x) := by
    rw [div_le_iff₀ hD]
    have hZ0 : 0 ≤ Zm := le_trans hSc0 hSc
    have h1 : Real.sqrt (6 * x) ≤ (5 * x + PM) / Real.sqrt x := by
      rw [le_div_iff₀ hsx]; exact hs6
    calc Sc * (Cb * PM ^ 2 * Real.sqrt (6 * x) * ℓ)
        ≤ Zm * (Cb * PM ^ 2 * ((5 * x + PM) / Real.sqrt x) * ℓ ^ 3) := by
          apply mul_le_mul hSc _ (by positivity) hZ0
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (by nlinarith)
            hℓ0.le (by positivity)
      _ = Cb * (Zm * PM ^ 2 * ℓ ^ 3 / Real.sqrt x) * ((5 * x + PM) * ℓ) / ℓ := by
          field_simp
      _ ≤ Cb * (Zm * PM ^ 2 * ℓ ^ 3 / Real.sqrt x) * ((5 * x + PM) * ℓ) := by
          apply div_le_self (by positivity) hℓ
  have hsplit : (x + 2 * PM) * e / ((5 * x + PM) * ℓ) -
      (Cb * (1 / Mb) * ℓ ^ 3 * (q * (x + 2 * PM) * e) / ((5 * x + PM) * ℓ) +
        Cb * (1 / Mb) * ℓ ^ 3 * (Sc * PM) / ((5 * x + PM) * ℓ) +
        Sc * (Cb * PM ^ 2 * Real.sqrt (6 * x) * ℓ) / ((5 * x + PM) * ℓ)) =
      1 / ((5 * x + PM) * ℓ) * ((x + 2 * PM) * e -
        (Cb * (1 / Mb) * ℓ ^ 3 * (q * (x + 2 * PM) * e + Sc * PM) +
          Sc * (Cb * PM ^ 2 * Real.sqrt (6 * x) * ℓ))) := by
    field_simp
  have hkey : e / (5 * ℓ) - 2 * Cb * (qM * ℓ ^ 3 * e / Mb + Zm * PM ^ 2 * ℓ ^ 3 / Real.sqrt x) ≤
      1 / ((5 * x + PM) * ℓ) * ((x + 2 * PM) * e -
        (Cb * (1 / Mb) * ℓ ^ 3 * (q * (x + 2 * PM) * e + Sc * PM) +
          Sc * (Cb * PM ^ 2 * Real.sqrt (6 * x) * ℓ))) := by
    rw [← hsplit]
    have hz : 0 ≤ Cb * (qM * ℓ ^ 3 * e / Mb) := by
      have : 0 ≤ qM := le_trans hq0 hq
      positivity
    nlinarith [hmain, ha, hb, hc, hz]
  calc n * (e / (5 * ℓ) - 2 * Cb * (qM * ℓ ^ 3 * e / Mb + Zm * PM ^ 2 * ℓ ^ 3 / Real.sqrt x))
      ≤ n * (1 / ((5 * x + PM) * ℓ) * ((x + 2 * PM) * e -
        (Cb * (1 / Mb) * ℓ ^ 3 * (q * (x + 2 * PM) * e + Sc * PM) +
          Sc * (Cb * PM ^ 2 * Real.sqrt (6 * x) * ℓ)))) := mul_le_mul_of_nonneg_left hkey hn
    _ = _ := by ring

/-- the candidate shifts `j = 2^K − i` are distinct. -/
lemma jc_inj {K0 W h : ℕ} (hK0h : 2 * h ≤ 2 ^ K0) {c c' : ℕ × ℕ}
    (hc : c ∈ (Ico K0 (K0 + W)) ×ˢ (Icc 1 (h - 1))) (hc' : c' ∈ (Ico K0 (K0 + W)) ×ˢ (Icc 1 (h - 1)))
    (heq : 2 ^ c.1 - c.2 = 2 ^ c'.1 - c'.2) : c = c' := by
  obtain ⟨K, i⟩ := c
  obtain ⟨K', i'⟩ := c'
  simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hc hc'
  simp only at heq
  have hK : 2 ^ K0 ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hc.1.1
  have hK' : 2 ^ K0 ≤ 2 ^ K' := Nat.pow_le_pow_right (by norm_num) hc'.1.1
  have hKK : K = K' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : 2 ^ (K + 1) ≤ 2 ^ K' := Nat.pow_le_pow_right (by norm_num) hlt
      rw [pow_succ] at this
      omega
    · have : 2 ^ (K' + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hlt
      rw [pow_succ] at this
      omega
  subst hKK
  have : i = i' := by omega
  rw [this]


/-! ## part 4: GlueDesign -/

set_option maxHeartbeats 4000000 in
theorem glue_design : GlueDesign := by
  intro hB
  obtain ⟨Cb, hCb, X0, hH3⟩ := hB
  refine ⟨2 * Cb, by positivity, X0, ?_⟩
  intro x h W K0 Y z m Mb hok
  obtain ⟨hx2, hh2, hK0h, hmK0, hY, hMb, hpool, hsize⟩ := hok
  by_cases hV : Vlow (2 * Cb) x h W K0 Y z m Mb ≤ 0
  · exact ⟨x, le_rfl, by omega, hV.trans (Nat.cast_nonneg _)⟩
  push_neg at hV
  have hW : 1 ≤ W := by
    by_contra hW0
    have hW0' : W = 0 := by omega
    apply absurd hV
    push_neg
    simp [Vlow, hW0']
  have hK4 : 4 ≤ 2 ^ K0 := by omega
  have hK02 : 2 ≤ K0 := by
    by_contra hk
    have : 2 ^ K0 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hY4 : 4 ≤ Y := by
    have : 2 ^ 3 ≤ 2 ^ (K0 + W) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- abbreviations
  set E := pool Y with hE
  set PP := ((Finset.range (z + 1)).filter Nat.Prime) \ E with hPP
  set SS := PP.powersetCard m with hSS
  set ND := nD h W K0 m with hND
  set PM := Pmax h W K0 Y m with hPMdef
  have hPMeq : PM = (5 * Y) ^ ND := rfl
  set CF : Finset (ℕ × ℕ) := (Finset.Ico K0 (K0 + W)) ×ˢ (Finset.Icc 1 (h - 1)) with hCF
  set SF : Finset ((ℕ × ℕ) × ℕ) := (CF ×ˢ Finset.range (K0 + W)).filter
    (fun t => t.2 < t.1.1 - (m + 1)) with hSF
  have hPM1 : 1 ≤ PM := by rw [hPMeq]; exact Nat.one_le_pow _ _ (by omega)
  have hxPM : PM ^ 7 * z ^ m * (X0 + z + 5 * Y + 10) ≤ x := hsize
  have hPM7 : PM ≤ PM ^ 7 := Nat.le_self_pow (by norm_num) PM
  -- membership in CF
  have hCFmem : ∀ c ∈ CF, K0 ≤ c.1 ∧ c.1 < K0 + W ∧ 1 ≤ c.2 ∧ c.2 ≤ h - 1 := by
    intro c hc
    simp only [hCF, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hc
    omega
  -- 2^K ≥ 2h on CF, so the shifts are positive and below 2Y
  have hjc : ∀ c ∈ CF, 2 ^ c.1 - c.2 + c.2 = 2 ^ c.1 ∧ 2 ^ c.1 - c.2 < 2 * Y := by
    intro c hc
    obtain ⟨h1, h2, h3, h4⟩ := hCFmem c hc
    have a1 : 2 ^ K0 ≤ 2 ^ c.1 := Nat.pow_le_pow_right (by norm_num) h1
    have a2 : 2 ^ c.1 < 2 ^ (K0 + W) := Nat.pow_lt_pow_right (by norm_num) h2
    omega
  -- slots
  have hSFcard : SF.card = ND := by
    rw [hSF]
    simp only [Finset.card_filter, Finset.sum_product]
    have hin : ∀ c ∈ CF, ∑ l ∈ Finset.range (K0 + W),
        (if l < c.1 - (m + 1) then 1 else 0) = c.1 - (m + 1) := by
      intro c hc
      rw [← Finset.card_filter]
      have : (Finset.range (K0 + W)).filter (· < c.1 - (m + 1)) = Finset.range (c.1 - (m + 1)) := by
        ext l
        have := hCFmem c hc
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [this, Finset.card_range]
    rw [Finset.sum_congr rfl hin, hCF]
    simp only [Finset.sum_product, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    rw [hND, nD, Finset.mul_sum]
    all_goals (apply Finset.sum_congr rfl; intro K _; first | rfl | (congr 1; omega) | omega)
  have hcardle : Fintype.card ({t // t ∈ SF} × Fin Mb) ≤ Fintype.card {p // p ∈ E} := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hSFcard]
    exact hpool
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcardle
  set q : {t // t ∈ SF} × Fin Mb → ℕ := fun tk => (emb tk).1 with hqdef
  have hq_inj : Function.Injective q := fun a b hab => emb.injective (Subtype.ext hab)
  have hqE : ∀ tk, q tk ∈ E := fun tk => (emb tk).2
  have hqP : ∀ tk, (q tk).Prime := fun tk => (Finset.mem_filter.mp (hqE tk)).2
  have hqlo : ∀ tk, 2 * Y < q tk := fun tk => (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hqE tk)).1).1
  have hqhi : ∀ tk, q tk ≤ 5 * Y := fun tk => (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hqE tk)).1).2
  -- per-design data
  set jc : ℕ × ℕ → ℕ := fun c => 2 ^ c.1 - c.2 with hjcdef
  set Pf : ({t // t ∈ SF} → Fin Mb) → ℕ := fun σ => ∏ t, q (t, σ t) with hPf
  set Qf : ({t // t ∈ SF} → Fin Mb) → ℕ × ℕ → ℕ := fun σ c =>
    ∏ t ∈ Finset.univ.filter (fun t : {t // t ∈ SF} => t.1.1 = c), q (t, σ t) with hQf
  set Df : ({t // t ∈ SF} → Fin Mb) → ℕ × ℕ → ℕ := fun σ c =>
    ∏ t ∈ Finset.univ.filter (fun t : {t // t ∈ SF} => ¬ t.1.1 = c), q (t, σ t) with hDf
  have hPQD : ∀ σ c, Pf σ = Qf σ c * Df σ c := fun σ c =>
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : {t // t ∈ SF} => t.1.1 = c) _).symm
  have hPfle : ∀ σ, Pf σ ≤ PM := by
    intro σ
    have := Finset.prod_le_pow_card (Finset.univ : Finset {t // t ∈ SF}) (fun t => q (t, σ t)) (5 * Y)
      (fun t _ => hqhi _)
    rw [Finset.card_univ, Fintype.card_coe, hSFcard] at this
    rw [hPMeq]
    exact this
  have hDpos : ∀ σ c, 0 < Df σ c := fun σ c => Finset.prod_pos (fun t _ => (hqP _).pos)
  have hQpos : ∀ σ c, 0 < Qf σ c := fun σ c => Finset.prod_pos (fun t _ => (hqP _).pos)
  have hDdvd : ∀ σ c, Df σ c ∣ Pf σ := fun σ c => ⟨Qf σ c, by rw [mul_comm]; exact hPQD σ c⟩
  have hQdvd : ∀ σ c, Qf σ c ∣ Pf σ := fun σ c => ⟨Df σ c, hPQD σ c⟩
  have hPfpos : ∀ σ, 0 < Pf σ := fun σ => Finset.prod_pos (fun t _ => (hqP _).pos)
  have hDle : ∀ σ c, Df σ c ≤ PM := fun σ c =>
    le_trans (Nat.le_of_dvd (hPfpos σ) (hDdvd σ c)) (hPfle σ)
  have hQle : ∀ σ c, Qf σ c ≤ PM := fun σ c =>
    le_trans (Nat.le_of_dvd (hPfpos σ) (hQdvd σ c)) (hPfle σ)
  -- block sizes
  have hblock : ∀ c ∈ CF, (Finset.univ.filter (fun t : {t // t ∈ SF} => t.1.1 = c)).card = c.1 - (m + 1) := by
    intro c hc
    symm
    rw [← Finset.card_range (c.1 - (m + 1))]
    apply Finset.card_bij (fun (l : ℕ) (hl : l ∈ Finset.range (c.1 - (m + 1))) =>
      (⟨(c, l), by
        rw [hSF, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        have := hCFmem c hc
        rw [Finset.mem_range] at hl
        exact ⟨⟨hc, show l < K0 + W by omega⟩, hl⟩⟩ : {t // t ∈ SF}))
    · intro l hl; simp
    · intro l1 _ l2 _ h12; simp only [Subtype.mk.injEq, Prod.mk.injEq] at h12; exact h12.2
    · intro t ht
      rw [Finset.mem_filter] at ht
      have htSF : t.1 ∈ (CF ×ˢ Finset.range (K0 + W)).filter (fun t => t.2 < t.1.1 - (m + 1)) := t.2
      rw [Finset.mem_filter] at htSF
      refine ⟨t.1.2, ?_, ?_⟩
      · rw [Finset.mem_range, ← ht.2]; exact htSF.2
      · apply Subtype.ext; simp only; rw [← ht.2]
  have hsc_le : ∀ c ∈ CF, c.1 - (m + 1) ≤ ND := by
    intro c hc
    rw [← hblock c hc, ← hSFcard]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  have hQlo : ∀ σ, ∀ c ∈ CF, (2 * Y) ^ (c.1 - (m + 1)) ≤ Qf σ c := by
    intro σ c hc
    rw [← hblock c hc]
    exact Finset.pow_card_le_prod _ _ _ (fun t _ => (hqlo _).le)
  have hQhi : ∀ σ, ∀ c ∈ CF, Qf σ c ≤ (5 * Y) ^ (c.1 - (m + 1)) := by
    intro σ c hc
    rw [← hblock c hc]
    exact Finset.prod_le_pow_card _ _ _ (fun t _ => hqhi _)
  -- CRT
  have hcrt : ∀ σ : {t // t ∈ SF} → Fin Mb, ∃ r, x < r ∧ r < x + 2 * Pf σ ∧
      ∀ t ∈ (Finset.univ : Finset {t // t ∈ SF}), r ≡ jc t.1.1 [MOD q (t, σ t)] := by
    intro σ
    have hinj : Set.InjOn (fun t : {t // t ∈ SF} => q (t, σ t)) (Finset.univ : Finset {t // t ∈ SF}) := by
      intro a _ b _ hab
      exact (Prod.mk.inj (hq_inj hab)).1
    exact crt_exists Finset.univ (fun t => q (t, σ t)) (fun t => jc t.1.1) (fun t _ => hqP _) hinj x
  choose r hr using hcrt
  -- Vlow > 0 forces e > 0, hence a nonempty family of s and z^m ≥ 1
  have he0 : 0 ≤ esum Y z m :=
    Finset.sum_nonneg (fun A _ => Finset.prod_nonneg (fun p _ => by positivity))
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hℓ0 : 0 ≤ Real.log (6 * (x : ℝ)) := Real.log_nonneg (by linarith)
  have hesum_pos : 0 < esum Y z m := by
    rcases he0.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      apply absurd hV
      push_neg
      have hh1 : (0 : ℝ) ≤ (h : ℝ) - 1 := by
        have : (2 : ℝ) ≤ h := by exact_mod_cast hh2
        linarith
      have hz : 0 ≤ 2 * Cb * ((z : ℝ) ^ m * (Pmax h W K0 Y m : ℝ) ^ 2 *
          Real.log (6 * (x : ℝ)) ^ 3 / Real.sqrt x) := by positivity
      simp only [Vlow, ← heq, zero_div, mul_zero, zero_add, zero_sub]
      have : 0 ≤ ((h : ℝ) - 1) * W := mul_nonneg hh1 (Nat.cast_nonneg _)
      nlinarith
  have hesumSS : esum Y z m = ∑ A ∈ SS, ∏ p ∈ A, (1 : ℝ) / p := rfl
  have hSSmem : ∀ A ∈ SS, (∀ p ∈ A, p.Prime ∧ p ≤ z ∧ p ∉ E) ∧ A.card = m := by
    intro A hA
    rw [hSS, Finset.mem_powersetCard] at hA
    refine ⟨fun p hp => ?_, hA.2⟩
    have := hA.1 hp
    rw [hPP, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at this
    exact ⟨this.1.2, by omega, this.2⟩
  have hsA1 : ∀ A ∈ SS, 1 ≤ ∏ p ∈ A, p := fun A hA =>
    Finset.prod_pos (fun p hp => ((hSSmem A hA).1 p hp).1.pos)
  have hsAz : ∀ A ∈ SS, ∏ p ∈ A, p ≤ z ^ m := by
    intro A hA
    rw [← (hSSmem A hA).2]
    exact Finset.prod_le_pow_card _ _ _ (fun p hp => ((hSSmem A hA).1 p hp).2.1)
  have hSSne : SS.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hesumSS, hne, Finset.sum_empty] at hesum_pos
    exact lt_irrefl _ hesum_pos
  obtain ⟨A0, hA0⟩ := hSSne
  have hzm : 1 ≤ z ^ m := le_trans (hsA1 A0 hA0) (hsAz A0 hA0)
  have hSScard : SS.card ≤ z ^ m := by
    rw [hSS, Finset.card_powersetCard]
    refine le_trans (Nat.choose_le_pow _ _) (Nat.pow_le_pow_left ?_ m)
    calc PP.card ≤ ((Finset.range (z + 1)).filter Nat.Prime).card := Finset.card_le_card Finset.sdiff_subset
      _ ≤ ((Finset.range (z + 1)).erase 0).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          exact Finset.mem_erase.mpr ⟨hp.2.ne_zero, hp.1⟩
      _ = z := by rw [Finset.card_erase_of_mem (by simp), Finset.card_range]; simp
  -- size consequences of DesignOK
  set w := PM * z ^ m with hw
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hPMw : PM ≤ w := Nat.le_mul_of_pos_right PM hzm
  have hP6 : 1 ≤ PM ^ 6 := Nat.one_le_pow _ _ hPM1
  have hxw : w * (PM ^ 6 * (X0 + z + 5 * Y + 10)) ≤ x := by
    rw [show w * (PM ^ 6 * (X0 + z + 5 * Y + 10)) = PM ^ 7 * z ^ m * (X0 + z + 5 * Y + 10) by
      rw [hw]; ring]
    exact hxPM
  have hxw' : w * (X0 + z + 5 * Y + 10) ≤ x :=
    le_trans (Nat.mul_le_mul_left w (Nat.le_mul_of_pos_left _ hP6)) hxw
  have hx6x : 10 * PM + 5 * w + 2 * Y ≤ x := by
    have h1 : 4 * w ≤ w * Y := by have := Nat.mul_le_mul_left w hY4; omega
    have h2 : Y ≤ w * Y := Nat.le_mul_of_pos_left Y (by omega)
    have h3 : w * (X0 + z + 5 * Y + 10) = w * X0 + w * z + 5 * (w * Y) + 10 * w := by ring
    omega
  have hPM4 : PM ≤ 4 * x := by omega
  have h2Yx : 2 * Y < x := by omega
  -- the block primes, the shifts, and r = Q·a + j
  have hjcCF : ∀ c ∈ CF, jc c < 2 * Y := fun c hc => (hjc c hc).2
  set Bset : ({t // t ∈ SF} → Fin Mb) → ℕ × ℕ → Finset ℕ := fun σ c =>
    (Finset.univ.filter (fun t : {t // t ∈ SF} => t.1.1 = c)).image (fun t => q (t, σ t)) with hBset
  have hBinj : ∀ (σ : {t // t ∈ SF} → Fin Mb) (c : ℕ × ℕ), Set.InjOn (fun t : {t // t ∈ SF} => q (t, σ t))
      (Finset.univ.filter (fun t : {t // t ∈ SF} => t.1.1 = c) : Set {t // t ∈ SF}) := by
    intro σ c a _ b _ hab
    exact (Prod.mk.inj (hq_inj hab)).1
  have hQB : ∀ (σ : {t // t ∈ SF} → Fin Mb) (c : ℕ × ℕ), Qf σ c = ∏ p ∈ Bset σ c, p := fun σ c =>
    (Finset.prod_image (f := fun p => p) (hBinj σ c)).symm
  have hBcard : ∀ σ, ∀ c ∈ CF, (Bset σ c).card = c.1 - (m + 1) := fun σ c hc => by
    rw [hBset, Finset.card_image_of_injOn (hBinj σ c), hblock c hc]
  have hBmem : ∀ (σ : {t // t ∈ SF} → Fin Mb) (c : ℕ × ℕ), ∀ p ∈ Bset σ c, p ∈ E ∧ ∃ t : {t // t ∈ SF}, t.1.1 = c ∧ p = q (t, σ t) := by
    intro σ c p hp
    rw [hBset, Finset.mem_image] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨hqE _, t, (Finset.mem_filter.mp ht).2, rfl⟩
  have hdvdQ : ∀ σ, ∀ c ∈ CF, Qf σ c ∣ r σ - jc c := by
    intro σ c hc
    rw [hQB]
    apply Finset.prod_primes_dvd
    · intro p hp
      obtain ⟨hpE, -⟩ := hBmem σ c p hp
      exact (Finset.mem_filter.mp hpE).2.prime
    · intro p hp
      obtain ⟨-, t, htc, rfl⟩ := hBmem σ c p hp
      have h1 := (hr σ).2.2 t (Finset.mem_univ _)
      rw [htc] at h1
      exact (Nat.modEq_iff_dvd' (by have := hjcCF c hc; have := (hr σ).1; omega)).mp h1.symm
  set a : ({t // t ∈ SF} → Fin Mb) → ℕ × ℕ → ℕ := fun σ c => (r σ - jc c) / Qf σ c with ha
  have hra : ∀ σ, ∀ c ∈ CF, r σ = Qf σ c * a σ c + jc c := by
    intro σ c hc
    have h1 := Nat.mul_div_cancel' (hdvdQ σ c hc)
    have h2 : jc c < r σ := by have := hjcCF c hc; have := (hr σ).1; omega
    simp only [ha]
    omega
  -- a prime dividing D comes from another block
  have hDprime : ∀ (σ : {t // t ∈ SF} → Fin Mb) (c : ℕ × ℕ) (k : ℕ), k.Prime → k ∣ Df σ c → ∃ t : {t // t ∈ SF}, ¬ t.1.1 = c ∧ k = q (t, σ t) := by
    intro σ c k hk hkd
    obtain ⟨t, ht, hkt⟩ := (Prime.dvd_finsetProd_iff hk.prime _).mp hkd
    exact ⟨t, (Finset.mem_filter.mp ht).2, (Nat.prime_dvd_prime_iff_eq hk (hqP _)).mp hkt⟩
  have hcopa : ∀ σ, ∀ c ∈ CF, Nat.Coprime (a σ c) (Df σ c) := by
    intro σ c hc
    apply Nat.coprime_of_dvd
    intro k hk hka hkD
    obtain ⟨t, htc, rfl⟩ := hDprime σ c k hk hkD
    -- q(t) divides r − jc c, and r ≡ jc t.1.1 (mod q t)
    have hk1 : q (t, σ t) ∣ r σ - jc c := by
      rw [hra σ c hc]
      have : Qf σ c * a σ c + jc c - jc c = Qf σ c * a σ c := by omega
      rw [this]; exact Dvd.dvd.mul_left hka _
    have hle : jc c ≤ r σ := by have := hjcCF c hc; have := (hr σ).1; omega
    have hm1 : jc c ≡ r σ [MOD q (t, σ t)] := (Nat.modEq_iff_dvd' hle).mpr hk1
    have hm2 : r σ ≡ jc t.1.1 [MOD q (t, σ t)] := (hr σ).2.2 t (Finset.mem_univ _)
    have htCF : t.1.1 ∈ CF := by
      have ht2 : t.1 ∈ (CF ×ˢ Finset.range (K0 + W)).filter (fun t => t.2 < t.1.1 - (m + 1)) := t.2
      rw [Finset.mem_filter, Finset.mem_product] at ht2; exact ht2.1.1
    have heq := Nat.ModEq.eq_of_lt_of_lt (hm1.trans hm2)
      (lt_trans (hjcCF c hc) (hqlo _)) (lt_trans (hjcCF _ htCF) (hqlo _))
    exact htc (jc_inj hK0h htCF hc heq.symm)
  have hcopA : ∀ σ c, ∀ A ∈ SS, Nat.Coprime (∏ p ∈ A, p) (Df σ c) := by
    intro σ c A hA
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨hpP, -, hpE⟩ := (hSSmem A hA).1 p hp
    apply (Nat.Prime.coprime_iff_not_dvd hpP).mpr
    intro hpD
    obtain ⟨t, -, rfl⟩ := hDprime σ c p hpP hpD
    exact hpE (hqE _)
  have hres : ∀ σ, ∀ c ∈ CF, ∀ A ∈ SS, ∃ b, Nat.Coprime b (Df σ c) ∧
      ∀ p, p ≡ b [MOD Df σ c] → (∏ p ∈ A, p) * p ≡ a σ c [MOD Df σ c] :=
    fun σ c hc A hA => resid_exists _ _ _ (hDpos σ c) (hcopa σ c hc) (hcopA σ c A hA)
  choose! b hb1 hb2 using hres
  -- per-(σ, c, A) data
  set X' : ({t // t ∈ SF} → Fin Mb) → ℕ × ℕ → Finset ℕ → ℕ := fun σ c A =>
    (x + 2 * PM) / (Qf σ c * ∏ p ∈ A, p) + 1 with hX'
  set PS : ({t // t ∈ SF} → Fin Mb) → ℕ × ℕ → Finset ℕ → Finset ℕ := fun σ c A =>
    (Finset.Ioc (X' σ c A) (5 * X' σ c A)).filter
      (fun p => p.Prime ∧ p ≡ b σ c A [MOD Df σ c]) with hPS
  set U : ({t // t ∈ SF} → Fin Mb) → Finset ℕ := fun σ =>
    (Finset.Icc x (6 * x)).filter (fun u => u ≡ r σ [MOD Pf σ]) with hU
  have hbig : X0 + z + 5 * Y + 10 ≤ PM ^ 6 * (X0 + z + 5 * Y + 10) := Nat.le_mul_of_pos_left _ hP6
  have hX'lo : ∀ σ c, ∀ A ∈ SS,
      PM ^ 6 * (X0 + z + 5 * Y + 10) ≤ (x + 2 * PM) / (Qf σ c * ∏ p ∈ A, p) := by
    intro σ c A hA
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos (hQpos σ c) (hsA1 A hA))]
    have h1 : Qf σ c * ∏ p ∈ A, p ≤ w := Nat.mul_le_mul (hQle σ c) (hsAz A hA)
    calc PM ^ 6 * (X0 + z + 5 * Y + 10) * (Qf σ c * ∏ p ∈ A, p)
        ≤ PM ^ 6 * (X0 + z + 5 * Y + 10) * w := Nat.mul_le_mul_left _ h1
      _ = w * (PM ^ 6 * (X0 + z + 5 * Y + 10)) := by ring
      _ ≤ x := hxw
      _ ≤ x + 2 * PM := by omega
  have hX'up : ∀ σ c, ∀ A ∈ SS, X' σ c A ≤ x + 2 * PM + 1 := by
    intro σ c A hA
    simp only [hX']
    have := Nat.div_le_self (x + 2 * PM) (Qf σ c * ∏ p ∈ A, p)
    omega
  -- the hits
  have hhit : ∀ σ, ∀ c ∈ CF, ∀ A ∈ SS, ∀ p ∈ PS σ c A,
      Qf σ c * (∏ p ∈ A, p) * p + jc c ∈ U σ ∧ jc c < Qf σ c * (∏ p ∈ A, p) * p + jc c ∧
      (Qf σ c * (∏ p ∈ A, p) * p + jc c - jc c).divisors.card = 2 ^ c.1 := by
    intro σ c hc A hA p hp
    simp only [hPS, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hp1, hp2⟩, hpP, hpb⟩ := hp
    have hXlo := hX'lo σ c A hA
    have hQS1 : 0 < Qf σ c * ∏ p ∈ A, p := Nat.mul_pos (hQpos σ c) (hsA1 A hA)
    have hQSw : Qf σ c * ∏ p ∈ A, p ≤ w := Nat.mul_le_mul (hQle σ c) (hsAz A hA)
    have hp1' : (x + 2 * PM) / (Qf σ c * ∏ p ∈ A, p) + 1 < p := hp1
    have hp2' : p ≤ 5 * ((x + 2 * PM) / (Qf σ c * ∏ p ∈ A, p) + 1) := hp2
    have hpz : z < p := by omega
    have hp5Y : 5 * Y < p := by omega
    have hlt := Nat.lt_div_mul_add (a := x + 2 * PM) hQS1
    have hdm := Nat.div_mul_le_self (x + 2 * PM) (Qf σ c * ∏ p ∈ A, p)
    set t0 := (x + 2 * PM) / (Qf σ c * ∏ p ∈ A, p) with ht0
    set QS := Qf σ c * ∏ p ∈ A, p with hQS
    have hjc2 := hjcCF c hc
    have hu1 : x ≤ QS * p := by
      have : QS * (t0 + 1) ≤ QS * p := Nat.mul_le_mul_left _ hp1'.le
      nlinarith
    have hu2 : QS * p + jc c ≤ 6 * x := by
      have : QS * p ≤ QS * (5 * (t0 + 1)) := Nat.mul_le_mul_left _ hp2'
      nlinarith
    have hQSp : Qf σ c * (∏ p ∈ A, p) * p = QS * p := rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [hU, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have := hit_modEq (Qf σ c) (Df σ c) (∏ p ∈ A, p) p (a σ c) (jc c) (r σ) (hra σ c hc)
        (hb2 σ c hc A hA p hpb)
      rw [← hPQD σ c] at this
      exact this
    · have : 0 < QS * p := Nat.mul_pos hQS1 hpP.pos
      omega
    · rw [Nat.add_sub_cancel, hQS, hQB σ c]
      have hdisj : Disjoint (Bset σ c) A := by
        rw [Finset.disjoint_left]
        intro y hyB hyA
        exact ((hSSmem A hA).1 y hyA).2.2 (hBmem σ c y hyB).1
      have hpB : p ∉ Bset σ c := by
        intro hpB
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hBmem σ c p hpB).1).1).2
        omega
      have hpA : p ∉ A := by
        intro hpA
        have := ((hSSmem A hA).1 p hpA).2.1
        omega
      rw [hit_tau (Bset σ c) A p
        (fun y hy => (Finset.mem_filter.mp (hBmem σ c y hy).1).2)
        (fun y hy => ((hSSmem A hA).1 y hy).1) hpP hdisj hpB hpA card_divisors_prod_primes,
        hBcard σ c hc, (hSSmem A hA).2]
      congr 1
      have := (hCFmem c hc).1
      omega
  -- per-design count
  have hcountσ : ∀ σ, (∑ c ∈ CF, ∑ A ∈ SS, (PS σ c A).card) ≤
      ∑ u ∈ U σ, count (fun n : ℕ => n.divisors.card) u h := by
    intro σ
    have hstep1 : ∀ u ∈ U σ, (CF.filter (fun c => jc c < u ∧
        (u - jc c).divisors.card = 2 ^ c.1)).card ≤ count (fun n : ℕ => n.divisors.card) u h := by
      intro u _
      have hinj : Set.InjOn (fun c => u - jc c)
          (CF.filter (fun c => jc c < u ∧ (u - jc c).divisors.card = 2 ^ c.1) : Set (ℕ × ℕ)) := by
        intro c1 h1 c2 h2 h12
        rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
        have : jc c1 = jc c2 := by simp only at h12; omega
        exact jc_inj hK0h h1.1 h2.1 this
      rw [← Finset.card_image_of_injOn hinj]
      apply le_count_of_finset
      intro n hn
      rw [Finset.mem_image] at hn
      obtain ⟨c, hcF, rfl⟩ := hn
      rw [Finset.mem_filter] at hcF
      obtain ⟨hcCF, hju, hτ⟩ := hcF
      obtain ⟨_, _, h3, h4⟩ := hCFmem c hcCF
      exact window_ok (fun n : ℕ => n.divisors.card) u (jc c) c.2 c.1 h hju (hjc c hcCF).1 h3
        (by omega) hτ
    have hswap : ∑ u ∈ U σ, (CF.filter (fun c => jc c < u ∧
        (u - jc c).divisors.card = 2 ^ c.1)).card =
        ∑ c ∈ CF, ((U σ).filter (fun u => jc c < u ∧
          (u - jc c).divisors.card = 2 ^ c.1)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hstep3 : ∀ c ∈ CF, ∑ A ∈ SS, (PS σ c A).card ≤ ((U σ).filter (fun u => jc c < u ∧
        (u - jc c).divisors.card = 2 ^ c.1)).card := by
      intro c hc
      rw [← Finset.card_sigma]
      apply Finset.card_le_card_of_injOn (fun y => Qf σ c * (∏ p ∈ y.1, p) * y.2 + jc c)
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_sigma] at hy
        obtain ⟨hU', hj, hτ⟩ := hhit σ c hc y.1 hy.1 y.2 hy.2
        rw [Finset.mem_coe]
        exact Finset.mem_filter.mpr ⟨hU', hj, hτ⟩
      · intro y1 hy1 y2 hy2 h12
        rw [Finset.mem_coe, Finset.mem_sigma] at hy1 hy2
        obtain ⟨A1, p1⟩ := y1
        obtain ⟨A2, p2⟩ := y2
        simp only at h12 hy1 hy2
        have hp1 := hy1.2
        have hp2 := hy2.2
        simp only [hPS, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
        have hpz1 : z < p1 := by
          have h1 := hX'lo σ c A1 hy1.1
          have h2 : (x + 2 * PM) / (Qf σ c * ∏ p ∈ A1, p) + 1 < p1 := hp1.1.1
          omega
        have hpz2 : z < p2 := by
          have h1 := hX'lo σ c A2 hy2.1
          have h2 : (x + 2 * PM) / (Qf σ c * ∏ p ∈ A2, p) + 1 < p2 := hp2.1.1
          omega
        have h12' : (∏ p ∈ A1, p) * p1 = (∏ p ∈ A2, p) * p2 := by
          have : Qf σ c * ((∏ p ∈ A1, p) * p1) = Qf σ c * ((∏ p ∈ A2, p) * p2) := by
            rw [← mul_assoc, ← mul_assoc]; omega
          exact Nat.eq_of_mul_eq_mul_left (hQpos σ c) this
        have hp12 : p1 = p2 := by
          have hdvd : p1 ∣ (∏ p ∈ A2, p) * p2 := ⟨∏ p ∈ A1, p, by rw [← h12']; ring⟩
          rcases (Nat.Prime.dvd_mul hp1.2.1).mp hdvd with hd | hd
          · exfalso
            obtain ⟨y, hy, hpy⟩ := (Prime.dvd_finsetProd_iff hp1.2.1.prime _).mp hd
            have hyP := (hSSmem A2 hy2.1).1 y hy
            have := (Nat.prime_dvd_prime_iff_eq hp1.2.1 hyP.1).mp hpy
            omega
          · exact (Nat.prime_dvd_prime_iff_eq hp1.2.1 hp2.2.1).mp hd
        subst hp12
        have hs12 : ∏ p ∈ A1, p = ∏ p ∈ A2, p :=
          Nat.eq_of_mul_eq_mul_right hp1.2.1.pos h12'
        have hA12 : A1 = A2 := prod_primes_inj (fun y hy => ((hSSmem A1 hy1.1).1 y hy).1)
          (fun y hy => ((hSSmem A2 hy2.1).1 y hy).1) hs12
        subst hA12
        rfl
    calc ∑ c ∈ CF, ∑ A ∈ SS, (PS σ c A).card
        ≤ ∑ c ∈ CF, ((U σ).filter (fun u => jc c < u ∧ (u - jc c).divisors.card = 2 ^ c.1)).card :=
          Finset.sum_le_sum hstep3
      _ = ∑ u ∈ U σ, (CF.filter (fun c => jc c < u ∧ (u - jc c).divisors.card = 2 ^ c.1)).card :=
          hswap.symm
      _ ≤ ∑ u ∈ U σ, count (fun n : ℕ => n.divisors.card) u h := Finset.sum_le_sum hstep1
  -- first moment over the designs
  have hcardS : 0 < Fintype.card ({t // t ∈ SF} → Fin Mb) := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact pow_pos (by omega) _
  set n : ℝ := (Fintype.card ({t // t ∈ SF} → Fin Mb) : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hcardS
  set ℓ := Real.log (6 * (x : ℝ)) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hMbR : (1 : ℝ) ≤ Mb := by exact_mod_cast hMb
  have hPM1R : (1 : ℝ) ≤ PM := by exact_mod_cast hPM1
  have hPM4R : (PM : ℝ) ≤ 4 * x := by exact_mod_cast hPM4
  -- per (c, A): H3 + per_cA
  have hcA : ∀ c ∈ CF, ∀ A ∈ SS,
      n / ((5 * x + PM) * ℓ) * ((x + 2 * PM : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ) -
        (Cb * (1 / Mb) * ℓ ^ 3 * ((5 / 2 : ℝ) ^ (c.1 - (m + 1)) * (x + 2 * PM) /
          ((∏ p ∈ A, p : ℕ) : ℝ) + PM) + Cb * (PM : ℝ) ^ 2 * Real.sqrt (6 * x) * ℓ)) ≤
      ∑ σ, (Pf σ : ℝ) / (5 * x + Pf σ) * ((PS σ c A).card : ℝ) := by
    intro c hc A hA
    have hsc := hsc_le c hc
    have h5Y : (5 * Y) ^ (c.1 - (m + 1)) ≤ PM := by
      rw [hPMeq]; exact Nat.pow_le_pow_right (by omega) hsc
    have h2sA : (2 * Y) ^ (c.1 - (m + 1)) * (∏ p ∈ A, p) ≤ w := by
      have : (2 * Y) ^ (c.1 - (m + 1)) ≤ (5 * Y) ^ (c.1 - (m + 1)) := Nat.pow_le_pow_left (by omega) _
      exact Nat.mul_le_mul (le_trans this h5Y) (hsAz A hA)
    have h2sApos : 0 < (2 * Y) ^ (c.1 - (m + 1)) * (∏ p ∈ A, p) :=
      Nat.mul_pos (pow_pos (by omega) _) (hsA1 A hA)
    set XM := (x + 2 * PM) / ((2 * Y) ^ (c.1 - (m + 1)) * (∏ p ∈ A, p)) + 1 with hXM
    have hXMle : XM ≤ x + 2 * PM + 1 := by
      have := Nat.div_le_self (x + 2 * PM) ((2 * Y) ^ (c.1 - (m + 1)) * (∏ p ∈ A, p))
      omega
    have hX'XM : ∀ σ, X' σ c A ≤ XM := by
      intro σ
      simp only [hX', hXM]
      have : (2 * Y) ^ (c.1 - (m + 1)) * (∏ p ∈ A, p) ≤ Qf σ c * ∏ p ∈ A, p :=
        Nat.mul_le_mul_right _ (hQlo σ c hc)
      have := Nat.div_le_div_left (a := x + 2 * PM) this h2sApos
      omega
    have hPM6 : PM ^ 6 ≤ XM := by
      have : PM ^ 6 ≤ (x + 2 * PM) / ((2 * Y) ^ (c.1 - (m + 1)) * (∏ p ∈ A, p)) := by
        rw [Nat.le_div_iff_mul_le h2sApos]
        calc PM ^ 6 * ((2 * Y) ^ (c.1 - (m + 1)) * (∏ p ∈ A, p)) ≤ PM ^ 6 * w := Nat.mul_le_mul_left _ h2sA
          _ ≤ w * (PM ^ 6 * (X0 + z + 5 * Y + 10)) := by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
          _ ≤ x + 2 * PM := by omega
      omega
    have hη : ∀ d : ℕ, 1 < d →
        ((Finset.univ.filter (fun σ : {t // t ∈ SF} → Fin Mb => d ∣ Df σ c)).card : ℝ) ≤
          1 / Mb * Fintype.card ({t // t ∈ SF} → Fin Mb) := by
      intro d hd
      have h1 := card_dvd_design_le q hq_inj hqP
        (Finset.univ.filter (fun t : {t // t ∈ SF} => ¬ t.1.1 = c)) d hd
      have h1R : (Mb : ℝ) * ((Finset.univ.filter (fun σ : {t // t ∈ SF} → Fin Mb => d ∣ Df σ c)).card : ℝ) ≤
          Fintype.card ({t // t ∈ SF} → Fin Mb) := by exact_mod_cast h1
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith), mul_comm]
      exact h1R
    have hH := hH3 ({t // t ∈ SF} → Fin Mb) (fun σ => Df σ c) (fun σ => b σ c A)
      (fun σ => X' σ c A) (fun σ => (Qf σ c : ℝ)) PM XM (1 / Mb)
      (((5 * Y) ^ (c.1 - (m + 1)) : ℕ) : ℝ)
      (fun σ => ⟨hDpos σ c, hDle σ c⟩) (fun σ => hb1 σ c hc A hA)
      (fun σ => ⟨by have := hX'lo σ c A hA; simp only [hX']; omega, hX'XM σ⟩)
      (fun σ => ⟨Nat.cast_nonneg _, by exact_mod_cast hQhi σ c hc⟩) hPM6 hη
    exact per_cA (fun σ => Qf σ c) (fun σ => Df σ c) Pf (fun σ => (PS σ c A).card)
      (fun σ => X' σ c A) x PM Y (c.1 - (m + 1)) (∏ p ∈ A, p) XM Cb (1 / Mb) hx2 (by omega)
      (hsA1 A hA) hPM1 hPM4 hCb.le (by positivity) (fun σ => hPQD σ c) hPfle (fun σ => hDpos σ c)
      (fun σ => hQlo σ c hc) (fun σ => hQhi σ c hc) h5Y (fun σ => rfl) rfl
      (fun σ => by have := hX'up σ c A hA; omega) (by omega) hH
  -- sum over A: rate_final
  have hρ : ∀ c ∈ CF, n * (esum Y z m / (5 * ℓ) - 2 * Cb * ((5 / 2 : ℝ) ^ (K0 + W - (m + 1)) * ℓ ^ 3 *
        esum Y z m / Mb + (z : ℝ) ^ m * (PM : ℝ) ^ 2 * ℓ ^ 3 / Real.sqrt x)) ≤
      ∑ A ∈ SS, ∑ σ, (Pf σ : ℝ) / (5 * x + Pf σ) * ((PS σ c A).card : ℝ) := by
    intro c hc
    refine le_trans ?_ (Finset.sum_le_sum (fun A hA => hcA c hc A hA))
    rw [← Finset.mul_sum]
    set α := Cb * (1 / (Mb : ℝ)) * ℓ ^ 3 with hα
    set β := Cb * (PM : ℝ) ^ 2 * Real.sqrt (6 * x) * ℓ with hβ
    set qc := (5 / 2 : ℝ) ^ (c.1 - (m + 1)) with hqc
    set T := (x : ℝ) + 2 * PM with hT
    have hterm : ∀ A ∈ SS, T / ((∏ p ∈ A, p : ℕ) : ℝ) - (α * (qc * T / ((∏ p ∈ A, p : ℕ) : ℝ) + PM) + β) =
        (T - α * qc * T) * ∏ p ∈ A, (1 : ℝ) / p - (α * PM + β) := by
      intro A hA
      have hprod : ∏ p ∈ A, (1 : ℝ) / p = 1 / ((∏ p ∈ A, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
      rw [hprod]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, ← hesumSS]
    have hfin := rate_final n (esum Y z m) ℓ Cb Mb qc ((5 / 2 : ℝ) ^ (K0 + W - (m + 1))) PM
      (SS.card : ℝ) ((z : ℝ) ^ m) x hn0.le he0 hℓ1 hCb.le hMbR (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by have := (hCFmem c hc).2.1; omega)) hPM1R hPM4R
      (Nat.cast_nonneg _) (by exact_mod_cast hSScard) hxR
    refine le_trans hfin (le_of_eq ?_)
    rw [hα, hβ, hT]
    ring
  -- total
  have hcardCF : (CF.card : ℝ) = ((h : ℝ) - 1) * W := by
    rw [hCF, Finset.card_product, Nat.card_Ico, Nat.card_Icc, Nat.cast_mul,
      show K0 + W - K0 = W by omega, show h - 1 + 1 - 1 = h - 1 by omega,
      Nat.cast_sub (show 1 ≤ h by omega)]
    push_cast
    ring
  have hVeq : Vlow (2 * Cb) x h W K0 Y z m Mb = ((h : ℝ) - 1) * W * (esum Y z m / (5 * ℓ) -
      2 * Cb * ((5 / 2 : ℝ) ^ (K0 + W - (m + 1)) * ℓ ^ 3 * esum Y z m / Mb +
        (z : ℝ) ^ m * (PM : ℝ) ^ 2 * ℓ ^ 3 / Real.sqrt x)) := rfl
  set Φ : ({t // t ∈ SF} → Fin Mb) → ℝ := fun σ =>
    (Pf σ : ℝ) / (5 * x + Pf σ) * (∑ u ∈ U σ, (count (fun n : ℕ => n.divisors.card) u h : ℝ)) with hΦ
  have hfirst : n * Vlow (2 * Cb) x h W K0 Y z m Mb ≤ ∑ σ, Φ σ := by
    have h1 : ∀ σ, (Pf σ : ℝ) / (5 * x + Pf σ) * (∑ c ∈ CF, ∑ A ∈ SS, ((PS σ c A).card : ℝ)) ≤ Φ σ := by
      intro σ
      simp only [hΦ]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := hcountσ σ
      exact_mod_cast this
    have h2 : ∑ σ, (Pf σ : ℝ) / (5 * x + Pf σ) * (∑ c ∈ CF, ∑ A ∈ SS, ((PS σ c A).card : ℝ)) =
        ∑ c ∈ CF, ∑ A ∈ SS, ∑ σ, (Pf σ : ℝ) / (5 * x + Pf σ) * ((PS σ c A).card : ℝ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    have h3 : ∑ c ∈ CF, n * (esum Y z m / (5 * ℓ) - 2 * Cb * ((5 / 2 : ℝ) ^ (K0 + W - (m + 1)) *
        ℓ ^ 3 * esum Y z m / Mb + (z : ℝ) ^ m * (PM : ℝ) ^ 2 * ℓ ^ 3 / Real.sqrt x)) ≤
        ∑ c ∈ CF, ∑ A ∈ SS, ∑ σ, (Pf σ : ℝ) / (5 * x + Pf σ) * ((PS σ c A).card : ℝ) :=
      Finset.sum_le_sum hρ
    rw [Finset.sum_const, nsmul_eq_mul, hcardCF] at h3
    rw [hVeq]
    calc n * (((h : ℝ) - 1) * W * (esum Y z m / (5 * ℓ) - 2 * Cb * ((5 / 2 : ℝ) ^ (K0 + W - (m + 1)) *
          ℓ ^ 3 * esum Y z m / Mb + (z : ℝ) ^ m * (PM : ℝ) ^ 2 * ℓ ^ 3 / Real.sqrt x)))
        = ((h : ℝ) - 1) * W * (n * (esum Y z m / (5 * ℓ) - 2 * Cb * ((5 / 2 : ℝ) ^ (K0 + W - (m + 1)) *
          ℓ ^ 3 * esum Y z m / Mb + (z : ℝ) ^ m * (PM : ℝ) ^ 2 * ℓ ^ 3 / Real.sqrt x))) := by ring
      _ ≤ _ := h3
      _ = _ := h2.symm
      _ ≤ ∑ σ, Φ σ := Finset.sum_le_sum (fun σ _ => h1 σ)
  -- some design does at least as well as the average
  haveI : Nonempty (Fin Mb) := ⟨⟨0, by omega⟩⟩
  have hex : ∃ σ ∈ (Finset.univ : Finset ({t // t ∈ SF} → Fin Mb)),
      Vlow (2 * Cb) x h W K0 Y z m Mb ≤ Φ σ := by
    apply Finset.exists_le_of_sum_le Finset.univ_nonempty
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact hfirst
  obtain ⟨σ, -, hσ⟩ := hex
  -- inside that design, some u does at least as well
  have hPpos : 0 < Pf σ := Finset.prod_pos (fun t _ => (hqP _).pos)
  have hPR : (0 : ℝ) < Pf σ := by exact_mod_cast hPpos
  have hUcard := card_modEq_Icc_mul_le x (Pf σ) (r σ) hPpos
  have hUcardR : ((U σ).card : ℝ) * Pf σ ≤ 5 * x + Pf σ := by exact_mod_cast hUcard
  have hS1 : Vlow (2 * Cb) x h W K0 Y z m Mb * (5 * x + Pf σ) ≤
      Pf σ * ∑ u ∈ U σ, (count (fun n : ℕ => n.divisors.card) u h : ℝ) := by
    have := hσ
    simp only [hΦ] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
    linarith
  set S := ∑ u ∈ U σ, (count (fun n : ℕ => n.divisors.card) u h : ℝ) with hS
  have hS2 : ((U σ).card : ℝ) * Vlow (2 * Cb) x h W K0 Y z m Mb ≤ S := by
    have h1 : ((U σ).card : ℝ) * Pf σ * Vlow (2 * Cb) x h W K0 Y z m Mb ≤
        (5 * x + Pf σ) * Vlow (2 * Cb) x h W K0 Y z m Mb := mul_le_mul_of_nonneg_right hUcardR hV.le
    have h2 : ((U σ).card : ℝ) * Vlow (2 * Cb) x h W K0 Y z m Mb * Pf σ ≤ S * Pf σ := by
      nlinarith
    exact le_of_mul_le_mul_right h2 hPR
  have hUne : (U σ).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : S = 0 := by rw [hS, hne, Finset.sum_empty]
    rw [this] at hS1
    have : 0 < Vlow (2 * Cb) x h W K0 Y z m Mb * (5 * x + Pf σ) := by positivity
    linarith
  obtain ⟨u, hu, hcu⟩ := Finset.exists_le_of_sum_le hUne
    (show ∑ u ∈ U σ, Vlow (2 * Cb) x h W K0 Y z m Mb ≤ ∑ u ∈ U σ,
      (count (fun n : ℕ => n.divisors.card) u h : ℝ) by
      rw [Finset.sum_const, nsmul_eq_mul]; exact hS2)
  simp only [hU, Finset.mem_filter, Finset.mem_Icc] at hu
  exact ⟨u, hu.1.1, hu.1.2, hcu⟩





end WE14Tau

/-! ## The parameters (GlueParams) -/

namespace WE14Tau

open Finset Real Filter ArithmeticFunction
open scoped Classical
open OMA.S_erdos_122

namespace GP

/-! ### Elementary growth facts -/

theorem sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) * (n + 1) ≤ 2 * (n * n) := by nlinarith
    calc (n + 1) * (n + 1) ≤ 2 * (n * n) := h1
      _ ≤ 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

theorem mul_le_two_pow (q t : ℕ) (ht : q + 4 ≤ t) : q * t ≤ 2 ^ t :=
  le_trans (Nat.mul_le_mul_right t (by omega)) (sq_le_two_pow t (by omega))

theorem lin_le_two_pow (n : ℕ) (hn : 10 ≤ n) : 28 * n + 42 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    calc 28 * (n + 1) + 42 ≤ 2 * (28 * n + 42) := by omega
      _ ≤ 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

/-! ### The pool -/

/-- `∑_{p ∈ pool} 1/p ≤ 3Y/(2Y+1) ≤ 2`. -/
theorem pool_inv_sum_le (Y : ℕ) : (∑ p ∈ pool Y, (1 : ℝ) / p) ≤ 2 := by
  have hcard : (pool Y).card ≤ 3 * Y := by
    calc (pool Y).card ≤ (Finset.Ioc (2 * Y) (5 * Y)).card := Finset.card_filter_le _ _
      _ = 3 * Y := by rw [Nat.card_Ioc]; omega
  have hterm : ∀ p ∈ pool Y, (1 : ℝ) / p ≤ 1 / (2 * (Y : ℝ) + 1) := by
    intro p hp
    simp only [pool, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp1 : 2 * Y + 1 ≤ p := hp.1.1
    have hp1' : (2 * (Y : ℝ) + 1) ≤ p := by exact_mod_cast hp1
    exact one_div_le_one_div_of_le (by positivity) hp1'
  have hcardR : ((pool Y).card : ℝ) ≤ 3 * Y := by exact_mod_cast hcard
  calc (∑ p ∈ pool Y, (1 : ℝ) / p) ≤ (pool Y).card • (1 / (2 * (Y : ℝ) + 1)) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ = (pool Y).card / (2 * (Y : ℝ) + 1) := by rw [nsmul_eq_mul]; ring
    _ ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
        linarith

/-- `θ(5Y) − θ(2Y)` is the sum of `log p` over the pool. -/
theorem theta_diff_eq (Y : ℕ) :
    Chebyshev.theta ((5 * Y : ℕ) : ℝ) - Chebyshev.theta ((2 * Y : ℕ) : ℝ) =
      ∑ p ∈ pool Y, Real.log p := by
  simp only [Chebyshev.theta, Nat.floor_natCast]
  rw [pool, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (2 * Y)) (by omega : 2 * Y ≤ 5 * Y)]
  ring

/-- Chebyshev: the pool `(2Y, 5Y]` with `Y = 2^(2y)` has at least `Y / (2(2y+3))` primes. -/
theorem pool_card_ge (y : ℕ) (hy : 10 ≤ y) :
    2 ^ (2 * y) ≤ 2 * (pool (2 ^ (2 * y))).card * (2 * y + 3) := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = 2 ^ (2 * y) := ⟨_, rfl⟩
  rw [← hY]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (2 : ℝ) ^ y := ⟨_, rfl⟩
  have hPpos : 0 < P := by rw [hP]; positivity
  have hYR : (Y : ℝ) = P * P := by rw [hY, hP]; push_cast; rw [← pow_add]; ring_nf
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlin : (14 : ℝ) * (2 * y + 3) ≤ P := by
    have h1 := lin_le_two_pow y hy
    have h2 : ((28 * y + 42 : ℕ) : ℝ) ≤ ((2 ^ y : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    rw [hP]; linarith
  have hP1 : (1 : ℝ) ≤ P := by
    have : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    linarith
  have hYpos : (0 : ℝ) < Y := by rw [hYR]; positivity
  have hY1 : (1 : ℝ) ≤ Y := by rw [hYR]; nlinarith
  have hlog8 : Real.log (8 * (Y : ℝ)) = (2 * y + 3) * Real.log 2 := by
    have h8 : (8 * (Y : ℝ)) = (2 : ℝ) ^ (2 * y + 3) := by
      rw [hY]; push_cast; rw [pow_add]; ring
    rw [h8, Real.log_pow]; push_cast; ring
  have hlog5 : Real.log (5 * (Y : ℝ)) ≤ (2 * y + 3) * Real.log 2 := by
    rw [← hlog8]; exact Real.log_le_log (by positivity) (by linarith)
  have hlog51 : Real.log (5 * (Y : ℝ) + 1) ≤ (2 * y + 3) * Real.log 2 := by
    rw [← hlog8]; exact Real.log_le_log (by positivity) (by linarith)
  have hlog5nn : 0 ≤ Real.log (5 * (Y : ℝ)) := Real.log_nonneg (by linarith)
  have hsqrt : Real.sqrt (5 * (Y : ℝ)) ≤ 3 * P := by
    calc Real.sqrt (5 * (Y : ℝ)) ≤ Real.sqrt ((3 * P) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [hYR]; nlinarith)
      _ = 3 * P := Real.sqrt_sq (by positivity)
  have hge := Chebyshev.theta_ge (5 * Y)
  have hle := Chebyshev.theta_le_log4_mul_x (x := ((2 * Y : ℕ) : ℝ)) (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hdiff := theta_diff_eq Y
  have hsum : ∑ p ∈ pool Y, Real.log p ≤ (pool Y).card * Real.log (5 * (Y : ℝ)) := by
    have h := Finset.sum_le_card_nsmul (pool Y) (fun p => Real.log p) (Real.log (5 * (Y : ℝ)))
      (by
        intro p hp
        simp only [pool, Finset.mem_filter, Finset.mem_Ioc] at hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
        have hp5 : (p : ℝ) ≤ 5 * Y := by exact_mod_cast hp.1.2
        exact Real.log_le_log hp0 hp5)
    simpa [nsmul_eq_mul] using h
  push_cast at hge hle hdiff
  have hcard0 : (0 : ℝ) ≤ (pool Y).card := Nat.cast_nonneg _
  have h1 : ((pool Y).card : ℝ) * Real.log (5 * (Y : ℝ)) ≤
      (pool Y).card * ((2 * y + 3) * Real.log 2) :=
    mul_le_mul_of_nonneg_left hlog5 hcard0
  have hsq : 2 * Real.sqrt (5 * (Y : ℝ)) * Real.log (5 * (Y : ℝ)) ≤
      2 * (3 * P) * ((2 * y + 3) * Real.log 2) := by
    have := mul_le_mul hsqrt hlog5 hlog5nn (by positivity)
    linarith
  have hnum : (2 * (y : ℝ) + 3) * (1 + 6 * P) ≤ P * P / 2 := by
    have hs : (0 : ℝ) ≤ 2 * y + 3 := by positivity
    have k1 : (2 * (y : ℝ) + 3) * 1 ≤ (2 * y + 3) * P := mul_le_mul_of_nonneg_left hP1 hs
    have k2 : 14 * (2 * (y : ℝ) + 3) * P ≤ P * P := mul_le_mul_of_nonneg_right hlin hPpos.le
    nlinarith
  have hnum' : (2 * (y : ℝ) + 3) * Real.log 2 + 2 * (3 * P) * ((2 * y + 3) * Real.log 2) ≤
      Real.log 2 * (P * P / 2) := by
    have := mul_le_mul_of_nonneg_left hnum hl2.le
    nlinarith
  rw [hlog4] at hle
  have key : Real.log 2 * ((Y : ℝ) / 2) ≤ (pool Y).card * ((2 * y + 3) * Real.log 2) := by
    rw [hYR] at hge hle hlog51 hsq hdiff hsum h1 ⊢
    linarith
  have key2 : (Y : ℝ) ≤ 2 * (pool Y).card * (2 * y + 3) := by
    have : Real.log 2 * ((Y : ℝ) / 2) ≤ Real.log 2 * ((pool Y).card * (2 * y + 3)) := by
      linarith
    have := le_of_mul_le_mul_left this hl2
    linarith
  exact_mod_cast key2

/-! ### Counting bound for `nD` -/

theorem nD_le (h W K0 m : ℕ) : nD h W K0 m ≤ h * (W * (K0 + W)) := by
  unfold nD
  apply Nat.mul_le_mul (Nat.sub_le h 1)
  calc ∑ K ∈ Finset.Ico K0 (K0 + W), (K - (m + 1))
        ≤ (Finset.Ico K0 (K0 + W)).card • (K0 + W) :=
          Finset.sum_le_card_nsmul _ _ _ (fun K hK => by
            have := (Finset.mem_Ico.mp hK).2
            omega)
    _ = W * (K0 + W) := by rw [Nat.card_Ico, smul_eq_mul, Nat.add_sub_cancel_left]

/-! ### Logarithm and `rpow` bounds -/

theorem log_six_bounds (x n : ℕ) (hx : x = 2 ^ n) :
    1 ≤ Real.log (6 * (x : ℝ)) ∧ Real.log (6 * (x : ℝ)) ≤ (n + 3) * Real.log 2 := by
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast Nat.one_le_two_pow
  have hpos : (0 : ℝ) < 6 * (x : ℝ) := by positivity
  constructor
  · rw [Real.le_log_iff_exp_le hpos]
    have h1 := Real.exp_one_lt_d9
    linarith
  · have h8 : 6 * (x : ℝ) ≤ (2 : ℝ) ^ (n + 3) := by
      rw [hx]; push_cast; rw [pow_add]
      have : (0 : ℝ) ≤ 2 ^ n := by positivity
      linarith
    calc Real.log (6 * (x : ℝ)) ≤ Real.log ((2 : ℝ) ^ (n + 3)) := Real.log_le_log hpos h8
      _ = (n + 3) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring

theorem rpow_log_two_le {ℓ T : ℝ} (hℓ1 : 1 ≤ ℓ) (hT : 0 ≤ T) (hℓ : ℓ ≤ 4 * T ^ 64) :
    ℓ ^ Real.log 2 ≤ 4 * T ^ 48 := by
  have hlog2 : Real.log 2 ≤ 3 / 4 := by have := Real.log_two_lt_d9; linarith
  have h1 : ℓ ^ Real.log 2 ≤ ℓ ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hℓ1 hlog2
  have hℓ0 : 0 ≤ ℓ := by linarith
  have h2 : (ℓ ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = ℓ ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0]; norm_num
  have h3 : ℓ ^ (3 : ℕ) ≤ (4 * T ^ 48) ^ (4 : ℕ) := by
    calc ℓ ^ (3 : ℕ) ≤ (4 * T ^ 64) ^ 3 := pow_le_pow_left₀ hℓ0 hℓ 3
      _ = 64 * T ^ 192 := by ring
      _ ≤ 256 * T ^ 192 := by have := pow_nonneg hT 192; linarith
      _ = (4 * T ^ 48) ^ 4 := by ring
  have h4 : ℓ ^ (3 / 4 : ℝ) ≤ 4 * T ^ 48 := by
    rw [← h2] at h3
    have h48 : 0 ≤ 4 * T ^ 48 := by have := pow_nonneg hT 48; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) h48 h3
  linarith

/-! ### `Vlow ≥ C h` from three inequalities -/

theorem vlow_core {C C0 ℓ e hR WR MbR q R2 : ℝ} (hC : 0 ≤ C) (hℓ : 0 < ℓ)
    (he : 0 < e) (hMb : 0 < MbR) (h2 : 2 ≤ hR) (hW0 : 0 ≤ WR)
    (h1 : 20 * C0 * q * ℓ ^ 4 ≤ MbR) (hR2 : 20 * C0 * R2 * ℓ ≤ e) (h3 : 20 * C * ℓ ≤ WR * e) :
    C * hR ≤ (hR - 1) * WR * (e / (5 * ℓ) - C0 * (q * ℓ ^ 3 * e / MbR + R2)) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = e / (20 * ℓ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have k1 : C0 * (q * ℓ ^ 3 * e / MbR) ≤ u := by
    rw [hu, mul_div_assoc', div_le_div_iff₀ hMb (by positivity)]
    calc C0 * (q * ℓ ^ 3 * e) * (20 * ℓ) = e * (20 * C0 * q * ℓ ^ 4) := by ring
      _ ≤ e * MbR := mul_le_mul_of_nonneg_left h1 he.le
  have k2 : C0 * R2 ≤ u := by
    rw [hu, le_div_iff₀ (by positivity)]
    linarith
  have k3 : e / (5 * ℓ) = 4 * u := by rw [hu]; field_simp; ring
  have k4 : WR * (2 * u) = WR * e / (10 * ℓ) := by rw [hu]; field_simp; ring
  have k5 : 2 * C ≤ WR * (2 * u) := by
    rw [k4, le_div_iff₀ (by positivity)]
    linarith
  have hinner : 2 * u ≤ e / (5 * ℓ) - C0 * (q * ℓ ^ 3 * e / MbR + R2) := by
    rw [k3, mul_add]; linarith
  have hh1 : 0 ≤ hR - 1 := by linarith
  calc C * hR ≤ (hR - 1) * (2 * C) := by nlinarith
    _ ≤ (hR - 1) * (WR * (2 * u)) := mul_le_mul_of_nonneg_left k5 hh1
    _ = (hR - 1) * WR * (2 * u) := by ring
    _ ≤ (hR - 1) * WR * (e / (5 * ℓ) - C0 * (q * ℓ ^ 3 * e / MbR + R2)) :=
        mul_le_mul_of_nonneg_left hinner (mul_nonneg hh1 hW0)

theorem vlow_ge (C C0 : ℝ) (x h W K0 Y z m Mb : ℕ) (hC : 0 ≤ C)
    (h2 : 2 ≤ h) (hMb : 1 ≤ Mb) (hℓ : 0 < Real.log (6 * (x : ℝ))) (he : 0 < esum Y z m)
    (hR1 : 20 * C0 * (5 / 2 : ℝ) ^ (K0 + W - (m + 1)) * Real.log (6 * (x : ℝ)) ^ 4 ≤ Mb)
    (hR2 : 20 * C0 * ((z : ℝ) ^ m * (Pmax h W K0 Y m : ℝ) ^ 2 * Real.log (6 * (x : ℝ)) ^ 3 /
        Real.sqrt x) * Real.log (6 * (x : ℝ)) ≤ esum Y z m)
    (hW : 20 * C * Real.log (6 * (x : ℝ)) ≤ W * esum Y z m) :
    C * h ≤ Vlow C0 x h W K0 Y z m Mb := by
  have hMbR : (0 : ℝ) < Mb := by exact_mod_cast hMb
  have h2R : (2 : ℝ) ≤ h := by exact_mod_cast h2
  simp only [Vlow]
  exact vlow_core hC hℓ he hMbR h2R (Nat.cast_nonneg W) hR1 hR2 hW

end GP


set_option maxHeartbeats 1600000 in
open GP in
/-- **`GlueParams` holds** (wE15): the parameter piece of the τ half of erdos-122, exactly as stated in the
interface. -/
theorem glueParams_holds : GlueParams := by
  intro hH4 C0 hC0 X1 A C hA hC N
  obtain ⟨c, hc, c1, c2, z0, H⟩ := hH4
  /- integer constants -/
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌈A⌉₊ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = ⌈C / c⌉₊ := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ, γ = ⌈C0⌉₊ := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈1 / c⌉₊ := ⟨_, rfl⟩
  obtain ⟨q4, hq4⟩ : ∃ q4 : ℕ, q4 = ⌈62 * |c1| + |c2|⌉₊ := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ q1 : ℕ, q1 = a + 52 + 128 * w := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℕ, K1 = 2 ^ (a + 12) * w * q1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = 400 + a + w + γ + κ + 3 * q1 + 7 * K1 + X1 + z0 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = Q + q4 + N + 4 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 ^ t := ⟨_, rfl⟩
  /- the constants as real bounds -/
  have hAa : A ≤ (2 : ℝ) ^ a := by
    have h1 : A ≤ (a : ℝ) := by rw [ha]; exact Nat.le_ceil A
    have h2 : (a : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self).le
    push_cast at h2
    linarith
  have hwc : C ≤ w * c := by
    have h1 : C / c ≤ (w : ℝ) := by rw [hw]; exact Nat.le_ceil _
    rwa [div_le_iff₀ hc] at h1
  have hC0γ : C0 ≤ (2 : ℝ) ^ γ := by
    have h1 : C0 ≤ (γ : ℝ) := by rw [hγ]; exact Nat.le_ceil C0
    have h2 : (γ : ℝ) ≤ ((2 ^ γ : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self).le
    push_cast at h2
    linarith
  have hκc : 1 ≤ c * (2 : ℝ) ^ κ := by
    have h1 : 1 / c ≤ (κ : ℝ) := by rw [hκ]; exact Nat.le_ceil _
    have h2 : (κ : ℝ) ≤ ((2 ^ κ : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self).le
    push_cast at h2
    rw [div_le_iff₀ hc] at h1
    have := mul_le_mul_of_nonneg_right h2 hc.le
    linarith
  have hq4R : 62 * |c1| + |c2| ≤ (q4 : ℝ) := by rw [hq4]; exact Nat.le_ceil _
  /- the master parameter `T = 2^t` -/
  have htT : t < T := by rw [hT]; exact Nat.lt_two_pow_self
  have hQT : Q ≤ T := by omega
  have hT1 : 1 ≤ T := by omega
  have hT400 : 400 ≤ T := by omega
  have hTpow : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j hij =>
    Nat.pow_le_pow_right (by omega) hij
  have hQmul : ∀ k : ℕ, Q * T ^ k ≤ T ^ (k + 1) := fun k => by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ hQT
  have hTk1 : ∀ k : ℕ, 1 ≤ T ^ k := fun k => Nat.one_le_pow _ _ (by omega)
  have hTt : ∀ k : ℕ, T ^ k = 2 ^ (k * t) := fun k => by rw [hT, ← pow_mul, mul_comm]
  have hT3 : T ≤ T ^ 3 := by simpa using hTpow 1 3 (by norm_num)
  have ht3 : t ≤ T ^ 3 := le_trans htT.le hT3
  have hT63 : T ≤ T ^ 63 := by simpa using hTpow 1 63 (by norm_num)
  have ht63 : t ≤ T ^ 63 := le_trans htT.le hT63
  have hT3_1 := hTk1 3
  have hT63_1 := hTk1 63
  have hQ3 : Q * T ^ 3 ≤ T ^ 4 := hQmul 3
  have hQ63 : Q * T ^ 63 ≤ T ^ 64 := hQmul 63
  /- the parameters -/
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = T ^ 64 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = 2 ^ (2 * E) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = 2 ^ (a + 2) * T ^ 48 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, Z = T ^ 62 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ, z = 2 ^ Z := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 128 * w * T ^ 3 := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, K0 = a + 3 + 48 * t + T := ⟨_, rfl⟩
  obtain ⟨yE, hyE⟩ : ∃ yE : ℕ, yE = T ^ 4 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = 2 ^ (2 * yE) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = a + 12 + w + q1 + 58 * t := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 2 * yE - ρ := ⟨_, rfl⟩
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℕ, Mb = 2 ^ β := ⟨_, rfl⟩
  obtain ⟨ND, hND⟩ : ∃ ND : ℕ, ND = h * (W * (K0 + W)) := ⟨_, rfl⟩
  obtain ⟨pe, hpe⟩ : ∃ pe : ℕ, pe = (2 * yE + 3) * ND := ⟨_, rfl⟩
  /- exponent inequalities (all in `ℕ`) -/
  have hF1 : K0 + W ≤ q1 * T ^ 3 := by
    have k1 : (a + 3) * 1 ≤ (a + 3) * T ^ 3 := Nat.mul_le_mul_left _ hT3_1
    rw [hK0, hW, hq1]
    linarith only [k1, ht3, hT3]
  have hND' : ND ≤ 2 ^ (a + 9) * w * q1 * T ^ 54 := by
    calc ND = h * (W * (K0 + W)) := hND
      _ ≤ h * (W * (q1 * T ^ 3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hF1)
      _ = 2 ^ (a + 9) * w * q1 * T ^ 54 := by rw [hh, hW]; ring
  have hyE8 : 2 * (2 * yE + 3) ≤ 8 * T ^ 4 := by
    have : 2 ≤ T ^ 4 := le_trans (by omega : 2 ≤ T) (by simpa using hTpow 1 4 (by norm_num))
    rw [hyE]; omega
  have hpeK : pe ≤ K1 * T ^ 58 := by
    calc pe = (2 * yE + 3) * ND := hpe
      _ ≤ (8 * T ^ 4) * (2 ^ (a + 9) * w * q1 * T ^ 54) := Nat.mul_le_mul (by omega) hND'
      _ = K1 * T ^ 58 := by rw [hK1]; ring
  have hK1T : K1 * T ^ 58 ≤ 2 ^ ρ := by
    rw [hK1, hTt 58, hρ]
    have k1 : w ≤ 2 ^ w := Nat.lt_two_pow_self.le
    have k2 : q1 ≤ 2 ^ q1 := Nat.lt_two_pow_self.le
    calc 2 ^ (a + 12) * w * q1 * 2 ^ (58 * t) ≤ 2 ^ (a + 12) * 2 ^ w * 2 ^ q1 * 2 ^ (58 * t) := by
          gcongr
      _ = 2 ^ (a + 12 + w + q1 + 58 * t) := by rw [← pow_add, ← pow_add, ← pow_add]
  have hF7 : ρ ≤ 2 * yE := by
    have k1 : (a + 12 + w + q1) * 1 ≤ (a + 12 + w + q1) * T ^ 3 := Nat.mul_le_mul_left _ hT3_1
    have k2 : (a + 12 + w + q1 + 58) * T ^ 3 ≤ Q * T ^ 3 := Nat.mul_le_mul_right _ (by omega)
    rw [hρ, hyE]
    linarith only [k1, k2, hQ3, ht3, Nat.zero_le (T ^ 4)]
  have hF8 : 5 + γ + 2 * (K0 + W) + 4 * (64 * t + 2) + ρ ≤ 2 * yE := by
    have k1 : (25 + γ + a + w + q1) * 1 ≤ (25 + γ + a + w + q1) * T ^ 3 :=
      Nat.mul_le_mul_left _ hT3_1
    have k2 : (339 + γ + a + w + 3 * q1) * T ^ 3 ≤ Q * T ^ 3 := Nat.mul_le_mul_right _ (by omega)
    rw [hρ, hyE]
    linarith only [k1, k2, hQ3, ht3, hF1, Nat.zero_le (T ^ 4)]
  have hβ' : 5 + γ + 2 * (K0 + W) + 4 * (64 * t + 2) ≤ β := by rw [hβ]; omega
  have hZT : Z * T = T ^ 63 := by rw [hZ]; ring
  have hF9 : 5 + γ + Z * T + 2 * pe + 4 * (64 * t + 2) + κ + 1 ≤ E := by
    have k1 : (14 + γ + κ) * 1 ≤ (14 + γ + κ) * T ^ 63 := Nat.mul_le_mul_left _ hT63_1
    have k2 : K1 * T ^ 58 ≤ K1 * T ^ 63 := Nat.mul_le_mul_left _ (hTpow 58 63 (by norm_num))
    have k3 : (271 + γ + κ + 2 * K1) * T ^ 63 ≤ Q * T ^ 63 := Nat.mul_le_mul_right _ (by omega)
    rw [hZT, hE]
    linarith only [k1, k2, k3, hQ63, ht63, hpeK]
  have hF10 : 7 * pe + Z * T + (X1 + Z + 2 * yE + 6) ≤ 2 * E := by
    have k1 : (X1 + 6) * 1 ≤ (X1 + 6) * T ^ 63 := Nat.mul_le_mul_left _ hT63_1
    have k2 : K1 * T ^ 58 ≤ K1 * T ^ 63 := Nat.mul_le_mul_left _ (hTpow 58 63 (by norm_num))
    have k3 : (7 * K1 + X1 + 10) * T ^ 63 ≤ Q * T ^ 63 := Nat.mul_le_mul_right _ (by omega)
    have k5 : T ^ 62 ≤ T ^ 63 := hTpow 62 63 (by norm_num)
    have k6 : T ^ 4 ≤ T ^ 63 := hTpow 4 63 (by norm_num)
    rw [hZT, hE, hZ, hyE]
    linarith only [k1, k2, k3, k5, k6, hQ63, hpeK, Nat.zero_le (T ^ 64)]
  have hF5 : K0 + W ≤ 2 * yE + 1 := by
    have k : q1 * T ^ 3 ≤ Q * T ^ 3 := Nat.mul_le_mul_right _ (by omega)
    rw [hyE]
    linarith only [k, hQ3, hF1, Nat.zero_le (T ^ 4)]
  /- H4, applied with the pool as `E`, `M = T` and `z = 2^Z` -/
  have hTZ : T ≤ Z := by rw [hZ]; simpa using hTpow 1 62 (by norm_num)
  have hzZ : Z < z := by rw [hz]; exact Nat.lt_two_pow_self
  have hz0 : z0 ≤ z := by omega
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogz : Real.log (z : ℝ) = Z * Real.log 2 := by
    rw [hz]; push_cast; rw [Real.log_pow]
  have hZR2 : (400 : ℝ) ≤ Z := by exact_mod_cast (show 400 ≤ Z by omega)
  have hZ0 : (0 : ℝ) ≤ Z := by positivity
  have hZL : 0.6931471803 * (Z : ℝ) ≤ Z * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hl2.le hZ0
    linarith
  have hLL0 : 0 ≤ Real.log (Real.log z) := by
    rw [hlogz]; apply Real.log_nonneg; linarith only [hZL, hZR2]
  have hLL1 : Real.log (Real.log z) ≤ 62 * t := by
    rw [hlogz]
    have hZpos : (0 : ℝ) < Z := by linarith
    have k1 : Real.log (Z * Real.log 2) ≤ Real.log Z := by
      apply Real.log_le_log (mul_pos hZpos hL2)
      have := mul_le_mul_of_nonneg_left hl2'.le hZ0
      linarith
    have hZr : (Z : ℝ) = (2 : ℝ) ^ (62 * t) := by rw [hZ, hTt]; norm_cast
    have k2 : Real.log (Z : ℝ) = ((62 * t : ℕ) : ℝ) * Real.log 2 := by rw [hZr, Real.log_pow]
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have k3 : ((62 * t : ℕ) : ℝ) * Real.log 2 ≤ 62 * t := by
      push_cast
      have := mul_le_mul_of_nonneg_left hl2'.le (by positivity : (0 : ℝ) ≤ 62 * t)
      linarith
    linarith only [k1, k2, k3]
  have hLL : c1 * Real.log (Real.log z) + c2 ≤ (T : ℝ) := by
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have k1 : c1 * Real.log (Real.log z) ≤ |c1| * (62 * t) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self c1) hLL0)
        (mul_le_mul_of_nonneg_left hLL1 (abs_nonneg c1))
    have k2 : c2 ≤ |c2| * t :=
      le_trans (le_abs_self c2) (le_mul_of_one_le_right (abs_nonneg c2) ht1)
    have k3 : (62 * |c1| + |c2|) * t ≤ (q4 : ℝ) * t :=
      mul_le_mul_of_nonneg_right hq4R (by positivity)
    have k4 : ((q4 * t : ℕ) : ℝ) ≤ ((T : ℕ) : ℝ) := by
      exact_mod_cast (show q4 * t ≤ T by rw [hT]; exact mul_le_two_pow q4 t (by omega))
    push_cast at k4
    linarith only [k1, k2, k3, k4]
  obtain ⟨m, hmT, he⟩ := H z hz0 (pool Y) (pool_inv_sum_le Y) T hLL
  have he' : c * (Z * Real.log 2) / ((T : ℝ) + 1) ≤ esum Y z m := by
    rw [← hlogz]; exact he
  /- lower bounds for `e = esum Y z m` -/
  have hZT1 : (T : ℝ) + 1 ≤ Z := by
    have k : T * T ≤ Z := by rw [hZ, ← pow_two]; exact hTpow 2 62 (by norm_num)
    have k2 : 2 * T ≤ T * T := Nat.mul_le_mul_right T (by omega)
    exact_mod_cast (show T + 1 ≤ Z by omega)
  have he_half : c / 2 ≤ esum Y z m := by
    refine le_trans ?_ he'
    rw [le_div_iff₀ (by positivity)]
    have k : ((T : ℝ) + 1) / 2 ≤ Z * Real.log 2 := by linarith only [hZT1, hZL, hZ0]
    have := mul_le_mul_of_nonneg_left k hc.le
    linarith
  have he_pos : 0 < esum Y z m := by linarith
  /- the logarithm `ℓ = log 6x` -/
  obtain ⟨hℓ1, hℓ2⟩ := log_six_bounds x (2 * E) hx
  push_cast at hℓ2
  have hER : (E : ℝ) = (T : ℝ) ^ 64 := by rw [hE]; norm_cast
  have hE400 : (400 : ℝ) ≤ E := by
    have k : T ≤ E := by rw [hE]; simpa using hTpow 1 64 (by norm_num)
    exact_mod_cast (show 400 ≤ E by omega)
  have hℓ3 : Real.log (6 * (x : ℝ)) ≤ 2 * E + 3 := by
    have := mul_le_mul_of_nonneg_left hl2'.le (by positivity : (0 : ℝ) ≤ 2 * E + 3)
    linarith only [this, hℓ2, hE400]
  have hℓ4 : Real.log (6 * (x : ℝ)) ≤ 4 * (T : ℝ) ^ 64 := by
    rw [← hER]; linarith only [hℓ3, hE400]
  have hTR : (T : ℝ) = (2 : ℝ) ^ t := by rw [hT]; norm_cast
  have hℓpow : Real.log (6 * (x : ℝ)) ≤ (2 : ℝ) ^ (64 * t + 2) := by
    have : (2 : ℝ) ^ (64 * t + 2) = 4 * (T : ℝ) ^ 64 := by rw [hTR]; ring
    rw [this]; exact hℓ4
  have hℓ0 : 0 ≤ Real.log (6 * (x : ℝ)) := by linarith only [hℓ1]
  have hl4 : Real.log (6 * (x : ℝ)) ^ 4 ≤ (2 : ℝ) ^ (4 * (64 * t + 2)) := by
    rw [pow_mul']; exact pow_le_pow_left₀ hℓ0 hℓpow 4
  /- the error term `R1` against `Mb` -/
  have hR1 : 20 * C0 * (5 / 2 : ℝ) ^ (K0 + W - (m + 1)) * Real.log (6 * (x : ℝ)) ^ 4 ≤
      (Mb : ℝ) := by
    have hq : (5 / 2 : ℝ) ^ (K0 + W - (m + 1)) ≤ (2 : ℝ) ^ (2 * (K0 + W)) := by
      calc (5 / 2 : ℝ) ^ (K0 + W - (m + 1)) ≤ 4 ^ (K0 + W - (m + 1)) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 4 ^ (K0 + W) := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
        _ = (2 : ℝ) ^ (2 * (K0 + W)) := by rw [pow_mul]; norm_num
    have b1 : (20 : ℝ) * C0 ≤ 2 ^ 5 * 2 ^ γ := mul_le_mul (by norm_num) hC0γ hC0.le (by positivity)
    have b2 := mul_le_mul b1 hq (by positivity) (by positivity)
    have b3 := mul_le_mul b2 hl4 (pow_nonneg hℓ0 4) (by positivity)
    have hMbR : (Mb : ℝ) = (2 : ℝ) ^ β := by rw [hMb]; norm_cast
    calc 20 * C0 * (5 / 2 : ℝ) ^ (K0 + W - (m + 1)) * Real.log (6 * (x : ℝ)) ^ 4
        ≤ 2 ^ 5 * 2 ^ γ * 2 ^ (2 * (K0 + W)) * 2 ^ (4 * (64 * t + 2)) := b3
      _ = (2 : ℝ) ^ (5 + γ + 2 * (K0 + W) + 4 * (64 * t + 2)) := by ring
      _ ≤ 2 ^ β := pow_le_pow_right₀ (by norm_num) hβ'
      _ = (Mb : ℝ) := hMbR.symm
  /- `Pmax` and the error term `R2` against `√x` -/
  have h5Y : 5 * Y ≤ 2 ^ (2 * yE + 3) := by
    have : 2 ^ (2 * yE + 3) = 8 * 2 ^ (2 * yE) := by rw [pow_add]; ring
    rw [this, hY]; omega
  have hnD : nD h W K0 m ≤ ND := by rw [hND]; exact nD_le h W K0 m
  have hPmaxN : Pmax h W K0 Y m ≤ 2 ^ pe := by
    unfold Pmax
    calc (5 * Y) ^ nD h W K0 m ≤ (2 ^ (2 * yE + 3)) ^ nD h W K0 m := Nat.pow_le_pow_left h5Y _
      _ ≤ (2 ^ (2 * yE + 3)) ^ ND := Nat.pow_le_pow_right (by positivity) hnD
      _ = 2 ^ pe := by rw [hpe, ← pow_mul]
  have hPmaxR : (Pmax h W K0 Y m : ℝ) ≤ (2 : ℝ) ^ pe := by exact_mod_cast hPmaxN
  have hzm : (z : ℝ) ^ m ≤ (2 : ℝ) ^ (Z * T) := by
    have : (z : ℝ) = (2 : ℝ) ^ Z := by rw [hz]; norm_cast
    rw [this, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hmT)
  have hsqrtx : Real.sqrt (x : ℝ) = (2 : ℝ) ^ E := by
    have : (x : ℝ) = ((2 : ℝ) ^ E) ^ 2 := by rw [hx, ← pow_mul, mul_comm]; norm_cast
    rw [this]; exact Real.sqrt_sq (by positivity)
  have hR2 : 20 * C0 * ((z : ℝ) ^ m * (Pmax h W K0 Y m : ℝ) ^ 2 * Real.log (6 * (x : ℝ)) ^ 3 /
      Real.sqrt x) * Real.log (6 * (x : ℝ)) ≤ esum Y z m := by
    rw [hsqrtx]
    have b1 : (20 : ℝ) * C0 ≤ 2 ^ 5 * 2 ^ γ := mul_le_mul (by norm_num) hC0γ hC0.le (by positivity)
    have b2 := mul_le_mul b1 hzm (by positivity) (by positivity)
    have b3 := mul_le_mul b2 (pow_le_pow_left₀ (Nat.cast_nonneg _) hPmaxR 2) (by positivity)
      (by positivity)
    have b4 := mul_le_mul b3 hl4 (pow_nonneg hℓ0 4) (by positivity)
    have hnum : 20 * C0 * (z : ℝ) ^ m * (Pmax h W K0 Y m : ℝ) ^ 2 * Real.log (6 * (x : ℝ)) ^ 4 ≤
        (2 : ℝ) ^ (5 + γ + Z * T + 2 * pe + 4 * (64 * t + 2)) := by
      refine le_trans b4 (le_of_eq ?_); ring
    have hexp : (2 : ℝ) ^ (5 + γ + Z * T + 2 * pe + 4 * (64 * t + 2)) * (2 * 2 ^ κ) ≤ 2 ^ E := by
      rw [← pow_succ', ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hrw : 20 * C0 * ((z : ℝ) ^ m * (Pmax h W K0 Y m : ℝ) ^ 2 * Real.log (6 * (x : ℝ)) ^ 3 /
        (2 : ℝ) ^ E) * Real.log (6 * (x : ℝ)) = (20 * C0 * (z : ℝ) ^ m *
        (Pmax h W K0 Y m : ℝ) ^ 2 * Real.log (6 * (x : ℝ)) ^ 4) / (2 : ℝ) ^ E := by ring
    rw [hrw, div_le_iff₀ (by positivity)]
    calc 20 * C0 * (z : ℝ) ^ m * (Pmax h W K0 Y m : ℝ) ^ 2 * Real.log (6 * (x : ℝ)) ^ 4
        ≤ (2 : ℝ) ^ (5 + γ + Z * T + 2 * pe + 4 * (64 * t + 2)) := hnum
      _ ≤ (2 : ℝ) ^ (5 + γ + Z * T + 2 * pe + 4 * (64 * t + 2)) * (c * 2 ^ κ) :=
          le_mul_of_one_le_right (by positivity) hκc
      _ = c / 2 * ((2 : ℝ) ^ (5 + γ + Z * T + 2 * pe + 4 * (64 * t + 2)) * (2 * 2 ^ κ)) := by
          ring
      _ ≤ esum Y z m * 2 ^ E := mul_le_mul he_half hexp (by positivity) he_pos.le
  /- the main term: `W e ≥ 20 C ℓ` -/
  have hWR : (W : ℝ) = 128 * w * (T : ℝ) ^ 3 := by rw [hW]; push_cast; ring
  have hZR' : (Z : ℝ) = (T : ℝ) ^ 62 := by rw [hZ]; norm_cast
  have hWe : 20 * C * Real.log (6 * (x : ℝ)) ≤ W * esum Y z m := by
    have hTR1 : (1 : ℝ) ≤ T := by exact_mod_cast hT1
    have hT0 : (0 : ℝ) ≤ T := by positivity
    have k1 : (2 * (E : ℝ) + 3) * ((T : ℝ) + 1) ≤ 6 * (T : ℝ) ^ 65 := by
      rw [hER]
      have a2 : (3 : ℝ) ≤ (T : ℝ) ^ 64 := by rw [← hER]; linarith only [hE400]
      calc (2 * (T : ℝ) ^ 64 + 3) * ((T : ℝ) + 1) ≤ (3 * (T : ℝ) ^ 64) * (2 * T) :=
            mul_le_mul (by linarith only [a2]) (by linarith only [hTR1]) (by positivity)
              (by positivity)
        _ = 6 * (T : ℝ) ^ 65 := by ring
    have k2 : (W : ℝ) * (c * (Z * Real.log 2) / ((T : ℝ) + 1)) ≤ W * esum Y z m :=
      mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg W)
    refine le_trans ?_ k2
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have hC' : (0 : ℝ) ≤ 20 * C := by linarith
    have k3 : Real.log (6 * (x : ℝ)) ≤ (2 * E + 3) * Real.log 2 := hℓ2
    have hX0 : (0 : ℝ) ≤ (T : ℝ) ^ 65 * Real.log 2 := mul_nonneg (by positivity) hL2.le
    have k5 := mul_le_mul_of_nonneg_right hwc hX0
    have k6 : 0 ≤ C * ((T : ℝ) ^ 65 * Real.log 2) := mul_nonneg (by linarith only [hC]) hX0
    calc 20 * C * Real.log (6 * (x : ℝ)) * ((T : ℝ) + 1)
        ≤ 20 * C * ((2 * E + 3) * Real.log 2) * ((T : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_left k3 hC'
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = 20 * C * Real.log 2 * ((2 * E + 3) * ((T : ℝ) + 1)) := by ring
      _ ≤ 20 * C * Real.log 2 * (6 * (T : ℝ) ^ 65) :=
          mul_le_mul_of_nonneg_left k1 (mul_nonneg hC' hL2.le)
      _ ≤ 128 * (w * c) * ((T : ℝ) ^ 65 * Real.log 2) := by linarith only [k5, k6]
      _ = W * (c * (Z * Real.log 2)) := by rw [hWR, hZR']; ring
  /- `h ≥ A (log 6x)^{log 2}` -/
  have hAc : A * Real.log (6 * (x : ℝ)) ^ Real.log 2 ≤ h := by
    have k1 := rpow_log_two_le hℓ1 (Nat.cast_nonneg T) hℓ4
    have hhR : (h : ℝ) = 2 ^ a * (4 * (T : ℝ) ^ 48) := by rw [hh]; push_cast; ring
    rw [hhR]
    exact mul_le_mul hAa k1 (Real.rpow_nonneg hℓ0 _) (by positivity)
  /- the conditions of `DesignOK` -/
  have hEx : 2 * E < x := by rw [hx]; exact Nat.lt_two_pow_self
  have hTE : T ≤ E := by rw [hE]; simpa using hTpow 1 64 (by norm_num)
  have hNx : N ≤ x := by omega
  have hx2 : 2 ≤ x := by omega
  have h2 : 2 ≤ h := by
    have k1 : 4 ≤ 2 ^ (a + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (a + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 ≤ 4 * 1 := by norm_num
      _ ≤ 2 ^ (a + 2) * T ^ 48 := Nat.mul_le_mul k1 (hTk1 48)
      _ = h := hh.symm
  have h3 : 2 * h ≤ 2 ^ K0 := by
    calc 2 * h = 2 ^ (a + 3 + 48 * t) := by rw [hh, hTt]; ring
      _ ≤ 2 ^ K0 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2 ^ (K0 + W) ≤ 2 * Y := by
    calc 2 ^ (K0 + W) ≤ 2 ^ (2 * yE + 1) := Nat.pow_le_pow_right (by norm_num) hF5
      _ = 2 * Y := by rw [hY, pow_succ]; ring
  have hMb1 : 1 ≤ Mb := by rw [hMb]; exact Nat.one_le_two_pow
  have hyE10 : 10 ≤ yE := by
    have k : T ≤ T ^ 4 := by simpa using hTpow 1 4 (by norm_num)
    omega
  have hpool := pool_card_ge yE hyE10
  rw [← hY] at hpool
  have h7 : nD h W K0 m * Mb ≤ (pool Y).card := by
    have k1 : nD h W K0 m * (2 * (2 * yE + 3)) ≤ K1 * T ^ 58 := by
      calc nD h W K0 m * (2 * (2 * yE + 3)) ≤ ND * (8 * T ^ 4) := Nat.mul_le_mul hnD hyE8
        _ ≤ (2 ^ (a + 9) * w * q1 * T ^ 54) * (8 * T ^ 4) := Nat.mul_le_mul_right _ hND'
        _ = K1 * T ^ 58 := by rw [hK1]; ring
    have k2 : nD h W K0 m * Mb * (2 * (2 * yE + 3)) ≤ (pool Y).card * (2 * (2 * yE + 3)) := by
      calc nD h W K0 m * Mb * (2 * (2 * yE + 3)) = (nD h W K0 m * (2 * (2 * yE + 3))) * Mb := by
            ring
        _ ≤ 2 ^ ρ * 2 ^ β := Nat.mul_le_mul (k1.trans hK1T) (le_of_eq hMb)
        _ = 2 ^ (2 * yE) := by rw [← pow_add]; congr 1; omega
        _ = Y := hY.symm
        _ ≤ 2 * (pool Y).card * (2 * yE + 3) := hpool
        _ = (pool Y).card * (2 * (2 * yE + 3)) := by ring
    exact Nat.le_of_mul_le_mul_right k2 (by omega)
  have hsumN : X1 + z + 5 * Y + 10 ≤ 2 ^ (X1 + Z + 2 * yE + 6) := by
    have e1 : 2 ^ (X1 + Z + 2 * yE + 6) = 4 * 2 ^ (X1 + Z + 2 * yE + 4) := by
      rw [show X1 + Z + 2 * yE + 6 = (X1 + Z + 2 * yE + 4) + 2 by ring, pow_add]; ring
    have k1 : X1 < 2 ^ X1 := Nat.lt_two_pow_self
    have k2 : 2 ^ X1 ≤ 2 ^ (X1 + Z + 2 * yE + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have k3 : z ≤ 2 ^ (X1 + Z + 2 * yE + 4) := by
      rw [hz]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have k4 : 2 ^ (2 * yE + 3) ≤ 2 ^ (X1 + Z + 2 * yE + 4) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have k5 : 2 ^ 4 ≤ 2 ^ (X1 + Z + 2 * yE + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at k5
    omega
  have h8 : Pmax h W K0 Y m ^ 7 * z ^ m * (X1 + z + 5 * Y + 10) ≤ x := by
    have hzmN : z ^ m ≤ 2 ^ (Z * T) := by
      rw [hz, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hmT)
    calc Pmax h W K0 Y m ^ 7 * z ^ m * (X1 + z + 5 * Y + 10)
        ≤ (2 ^ pe) ^ 7 * 2 ^ (Z * T) * 2 ^ (X1 + Z + 2 * yE + 6) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hPmaxN 7) hzmN) hsumN
      _ = 2 ^ (7 * pe + Z * T + (X1 + Z + 2 * yE + 6)) := by ring
      _ ≤ 2 ^ (2 * E) := Nat.pow_le_pow_right (by norm_num) hF10
      _ = x := hx.symm
  have hℓpos : 0 < Real.log (6 * (x : ℝ)) := by linarith
  refine ⟨x, h, W, K0, Y, z, m, Mb, hNx, ?_, ?_, hAc⟩
  · unfold DesignOK
    exact ⟨hx2, h2, h3, by omega, h5, hMb1, h7, h8⟩
  · exact vlow_ge C C0 x h W K0 Y z m Mb (by linarith) h2 hMb1 hℓpos he_pos hR1 hR2 hWe



end WE14Tau

/-! ## The τ half -/

namespace WE14Tau

open Finset Real Filter ArithmeticFunction
open scoped Classical
open OMA.S_erdos_122

theorem tau_of_pieces (hB : H3_BVavg) (hE : H4_ESym) (hG : GlueDesign) (hP : GlueParams) :
    Clusters (fun n : ℕ => n.divisors.card) (fun n : ℕ => Real.log n ^ Real.log 2) := by
  obtain ⟨C0, hC0, X1, hD⟩ := hG hB
  intro A C
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨x, h, W, K0, Y, z, m, Mb, hN, hok, hC, hA⟩ :=
    hP hE C0 hC0 X1 (max A 1) (max C 1) (le_max_right _ _) (le_max_right _ _) N
  obtain ⟨u, hxu, hu6, hcnt⟩ := hD x h W K0 Y z m Mb hok
  have hx2 : 2 ≤ x := hok.1
  refine ⟨u, le_trans hN hxu, (h : ℝ), ?_, ?_⟩
  · have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
    have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hu6' : (u : ℝ) ≤ 6 * (x : ℝ) := by exact_mod_cast hu6
    have hmono : Real.log u ^ Real.log 2 ≤ Real.log (6 * (x : ℝ)) ^ Real.log 2 :=
      Real.rpow_le_rpow hlogu (Real.log_le_log (by linarith) hu6') hl2
    have hp : 0 ≤ Real.log u ^ Real.log 2 := Real.rpow_nonneg hlogu _
    calc A * Real.log u ^ Real.log 2 ≤ max A 1 * Real.log u ^ Real.log 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hp
      _ ≤ max A 1 * Real.log (6 * (x : ℝ)) ^ Real.log 2 :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ h := hA
  · calc C * (h : ℝ) ≤ max C 1 * h :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
      _ ≤ Vlow C0 x h W K0 Y z m Mb := hC
      _ ≤ _ := hcnt


end WE14Tau


theorem OMA.solution : type_of% @OMA.S_erdos_122.main :=
  ⟨E122Omega.omega_half,
    WE14Tau.tau_of_pieces (WE14Tau.h3_of t4_holds t5_holds) E122H4.H4_ESym_holds
      WE14Tau.glue_design WE14Tau.glueParams_holds⟩
