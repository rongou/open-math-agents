import FormalConjectures.ErdosProblems.«820»

-- Problem: Erdős Problem 820, variant two_pow_upper
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/820.lean
--   (declaration Erdos820.erdos_820.variants.two_pow_upper)
-- Credit: @LordMike

/-!
# An upper bound for `K n` (Erdős Problem 820)

`K n` is the least `k ≥ 2` with `gcd (k ^ n - 1) (2 ^ n - 1) = 1`. We prove that
`K n < exp (n ^ ((c + ε) / log (log n)))` for large `n`.

The proof has three parts.

* `sAx`: Brun's pure sieve for a finite set of primes `p`, each with a set `B p` of
  forbidden residues.
* `K_bound`: `K n ≤ exp (90 * d(n) * (log n) ^ 3)` for `n ≥ 3`, where `d(n)` is the number of
  divisors of `n`. The sieve runs over the primes `p ∣ 2 ^ n - 1`, with `B p` the residues `r`
  with `r ^ n ≡ 1 (mod p)`. There are at most `gcd n (p - 1)` such residues, and
  `∑ gcd n (p - 1) / (p - 1) ≤ d(n) * (2 + log n)`.
* `dBd` and `main_of`: `d(n) ≤ n ^ (34 / log (log n))` for large `n`, and the final
  asymptotic comparison.
-/

open Finset Real

namespace E820

lemma bCt (X a q : ℕ) (hq : 0 < q) :
    (X : ℝ) / q - 1 ≤ (#{k ∈ range X | k ≡ a [MOD q]} : ℝ) ∧
      (#{k ∈ range X | k ≡ a [MOD q]} : ℝ) ≤ (X : ℝ) / q + 1 := by
  have h := Nat.count_modEq_card (b := X) hq a
  rw [Nat.count_eq_card_filter_range] at h
  rw [h]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((X / q : ℕ) : ℝ) ≤ (X : ℝ) / q := Nat.cast_div_le
  have h2 : (X : ℝ) / q < ((X / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hq']
    have h3 : X < (X / q + 1) * q := by
      have h4 := Nat.div_add_mod X q
      have h5 := Nat.mod_lt X hq
      grind
    exact_mod_cast h3
  push_cast
  constructor <;> split_ifs <;> linarith

lemma pSt (u b : ℝ) (hu : 0 ≤ u) (hb : 0 ≤ b) (s : ℕ) :
    (u + b) * u ^ s ≤ (u + b) ^ (s + 1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu (by linarith) s) (by linarith)

lemma sAr (A x V t bb u us Gn S G1 : ℝ) (hGS : Gn + S = G1)
    (h1L : A * (V - t / 3) - u * us ≤ G1) (h1U : G1 ≤ A * (V + t / 3) + u * us)
    (hSU : S ≤ A * x * (V + t) + bb * us) (hSL : A * x * (V - t) - bb * us ≤ S) :
    A * ((1 - x) * V - (1 + 3 * x) * (t / 3)) - (u + bb) * us ≤ Gn ∧
      Gn ≤ A * ((1 - x) * V + (1 + 3 * x) * (t / 3)) + (u + bb) * us := by
  constructor <;> linarith

/-- Brun's pure sieve on a residue class, with explicit error terms. -/
lemma sAx (X : ℕ) (B : ℕ → Finset ℕ) (s : ℕ) :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ B p ⊆ range p) → ∀ q a : ℕ, 0 < q →
      (∀ p ∈ P, Nat.Coprime q p) →
      (X : ℝ) / q * (∏ p ∈ P, (1 - (#(B p) : ℝ) / p) -
          (∏ p ∈ P, (1 + 3 * ((#(B p) : ℝ) / p))) / 3 ^ s) -
          (1 + ∑ p ∈ P, (#(B p) : ℝ)) ^ s ≤
        (#{k ∈ range X | k ≡ a [MOD q] ∧ ∀ p ∈ P, k % p ∉ B p} : ℝ) ∧
      (#{k ∈ range X | k ≡ a [MOD q] ∧ ∀ p ∈ P, k % p ∉ B p} : ℝ) ≤
        (X : ℝ) / q * (∏ p ∈ P, (1 - (#(B p) : ℝ) / p) +
          (∏ p ∈ P, (1 + 3 * ((#(B p) : ℝ) / p))) / 3 ^ s) +
          (1 + ∑ p ∈ P, (#(B p) : ℝ)) ^ s := by
  induction s with
  | zero =>
    intro P hP q a hq _
    have hx : ∀ p ∈ P, 0 ≤ (#(B p) : ℝ) / p ∧ (#(B p) : ℝ) / p ≤ 1 := by
      intro p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).1.pos
      have hc : (#(B p) : ℝ) ≤ p := by
        have h := card_le_card (hP p hp).2
        rw [card_range] at h
        exact_mod_cast h
      exact ⟨by positivity, (div_le_one hp0).2 hc⟩
    have hV0 : 0 ≤ ∏ p ∈ P, (1 - (#(B p) : ℝ) / p) :=
      prod_nonneg fun p hp => by grind
    have hV1 : ∏ p ∈ P, (1 - (#(B p) : ℝ) / p) ≤ 1 :=
      prod_le_one (fun p hp => by linarith [(hx p hp).2])
        (fun p hp => by linarith [(hx p hp).1])
    have hW : 1 ≤ ∏ p ∈ P, (1 + 3 * ((#(B p) : ℝ) / p)) := by
      calc (1 : ℝ) = ∏ p ∈ P, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one)
          (fun p hp => by linarith [(hx p hp).1])
    have hA : (0 : ℝ) ≤ (X : ℝ) / q := by positivity
    have hbox := bCt X a q hq
    have hle : (#{k ∈ range X | k ≡ a [MOD q] ∧ ∀ p ∈ P, k % p ∉ B p} : ℝ) ≤
        (#{k ∈ range X | k ≡ a [MOD q]} : ℝ) := by
      exact_mod_cast card_le_card (fun k hk => by
        simp only [mem_filter] at hk ⊢
        exact ⟨hk.1, hk.2.1⟩)
    rw [pow_zero, pow_zero, div_one]
    generalize (∏ p ∈ P, (1 - (#(B p) : ℝ) / p)) = V at *
    generalize (∏ p ∈ P, (1 + 3 * ((#(B p) : ℝ) / p))) = W at *
    generalize (X : ℝ) / q = A at *
    constructor
    · nlinarith
    · nlinarith
  | succ s ihs =>
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _ q a hq _
      have hbox := bCt X a q hq
      have hA : (0 : ℝ) ≤ (X : ℝ) / q := by positivity
      have h3 : (0 : ℝ) ≤ 1 / 3 ^ (s + 1) := by positivity
      have hset : {k ∈ range X | k ≡ a [MOD q] ∧ ∀ p ∈ (∅ : Finset ℕ), k % p ∉ B p} =
          {k ∈ range X | k ≡ a [MOD q]} := by
        ext k
        simp
      rw [hset, prod_empty, prod_empty, sum_empty, add_zero, one_pow]
      generalize (X : ℝ) / q = A at *
      generalize (1 : ℝ) / 3 ^ (s + 1) = e at *
      constructor
      · nlinarith
      · nlinarith
    | insert p P hpP ihP =>
      intro hP q a hq hcop
      have hPp := hP p (mem_insert_self p P)
      have hP' : ∀ p' ∈ P, p'.Prime ∧ B p' ⊆ range p' :=
        fun p' hp' => hP p' (mem_insert_of_mem hp')
      have hcop' : ∀ p' ∈ P, Nat.Coprime q p' :=
        fun p' hp' => hcop p' (mem_insert_of_mem hp')
      have hqp : Nat.Coprime q p := hcop p (mem_insert_self p P)
      have hp0 : 0 < p := hPp.1.pos
      have hcop2 : ∀ p' ∈ P, Nat.Coprime (q * p) p' := by
        intro p' hp'
        refine Nat.Coprime.mul_left (hcop' p' hp') ?_
        exact (Nat.coprime_primes hPp.1 (hP' p' hp').1).2 (fun h => hpP (h ▸ hp'))
      have I1 := ihP hP' q a hq hcop'
      have I0 := fun b : ℕ => ihs P hP' (q * p) (Nat.chineseRemainder hqp a b)
        (Nat.mul_pos hq hp0) hcop2
      have hGa : #{k ∈ range X | k ≡ a [MOD q] ∧ ∀ p' ∈ insert p P, k % p' ∉ B p'} =
          #({k ∈ range X | k ≡ a [MOD q] ∧ ∀ p' ∈ P, k % p' ∉ B p'}.filter
            (fun k => ¬ k % p ∈ B p)) := by
        congr 1
        ext k
        simp only [mem_filter, mem_range, forall_mem_insert]
        tauto
      have hGb : ∑ b ∈ B p, #{k ∈ range X | k ≡ (Nat.chineseRemainder hqp a b : ℕ) [MOD q * p] ∧
            ∀ p' ∈ P, k % p' ∉ B p'} =
          #({k ∈ range X | k ≡ a [MOD q] ∧ ∀ p' ∈ P, k % p' ∉ B p'}.filter
            (fun k => k % p ∈ B p)) := by
        rw [card_eq_sum_card_fiberwise (f := fun k => k % p) (t := B p)
          (fun k hk => mem_coe.2 (mem_filter.1 (mem_coe.1 hk)).2)]
        refine sum_congr rfl fun b hb => ?_
        congr 1
        ext k
        simp only [mem_filter, mem_range]
        have hb' : b < p := mem_range.1 (hPp.2 hb)
        have hc := (Nat.chineseRemainder hqp a b).2
        constructor
        · rintro ⟨hkX, hkc, hgood⟩
          obtain ⟨h1, h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hqp).2 hkc
          have hkb : k % p = b := by
            have h3 : k % p = b % p := h2.trans hc.2
            rwa [Nat.mod_eq_of_lt hb'] at h3
          exact ⟨⟨⟨hkX, h1.trans hc.1, hgood⟩, hkb ▸ hb⟩, hkb⟩
        · rintro ⟨⟨⟨hkX, hka, hgood⟩, -⟩, hkb⟩
          have hkp : k ≡ b [MOD p] := by
            show k % p = b % p
            rw [Nat.mod_eq_of_lt hb']
            omega
          exact ⟨hkX, (Nat.modEq_and_modEq_iff_modEq_mul hqp).1
            ⟨hka.trans hc.1.symm, hkp.trans hc.2.symm⟩, hgood⟩
      have hG : #{k ∈ range X | k ≡ a [MOD q] ∧ ∀ p' ∈ insert p P, k % p' ∉ B p'} +
          ∑ b ∈ B p, #{k ∈ range X | k ≡ (Nat.chineseRemainder hqp a b : ℕ) [MOD q * p] ∧
            ∀ p' ∈ P, k % p' ∉ B p'} =
          #{k ∈ range X | k ≡ a [MOD q] ∧ ∀ p' ∈ P, k % p' ∉ B p'} := by
        rw [hGa, hGb, add_comm]
        exact card_filter_add_card_filter_not _
      have hGr : (#{k ∈ range X | k ≡ a [MOD q] ∧ ∀ p' ∈ insert p P, k % p' ∉ B p'} : ℝ) +
          ∑ b ∈ B p, (#{k ∈ range X | k ≡ (Nat.chineseRemainder hqp a b : ℕ) [MOD q * p] ∧
            ∀ p' ∈ P, k % p' ∉ B p'} : ℝ) =
          (#{k ∈ range X | k ≡ a [MOD q] ∧ ∀ p' ∈ P, k % p' ∉ B p'} : ℝ) := by
        exact_mod_cast hG
      have hXqp : (X : ℝ) / ((q * p : ℕ) : ℝ) = (X : ℝ) / q / p := by grind
      rw [hXqp] at I0
      have hsumU := sum_le_sum (s := B p) fun b _ => (I0 b).2
      have hsumL := sum_le_sum (s := B p) fun b _ => (I0 b).1
      rw [sum_const, nsmul_eq_mul] at hsumU hsumL
      have hβ : (0 : ℝ) ≤ ∑ p' ∈ P, (#(B p') : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hbb : (0 : ℝ) ≤ (#(B p) : ℝ) := Nat.cast_nonneg _
      have hpow := pSt (1 + ∑ p' ∈ P, (#(B p') : ℝ)) (#(B p) : ℝ) (by linarith) hbb s
      rw [prod_insert hpP, prod_insert hpP, sum_insert hpP]
      generalize (#{k ∈ range X | k ≡ a [MOD q] ∧ ∀ p' ∈ insert p P, k % p' ∉ B p'} : ℝ) = Gn at *
      generalize (#{k ∈ range X | k ≡ a [MOD q] ∧ ∀ p' ∈ P, k % p' ∉ B p'} : ℝ) = G1 at *
      generalize (∑ b ∈ B p, (#{k ∈ range X | k ≡ (Nat.chineseRemainder hqp a b : ℕ) [MOD q * p] ∧
            ∀ p' ∈ P, k % p' ∉ B p'} : ℝ)) = S at *
      generalize (∏ p' ∈ P, (1 - (#(B p') : ℝ) / p')) = V at *
      generalize (∏ p' ∈ P, (1 + 3 * ((#(B p') : ℝ) / p'))) = W at *
      generalize (∑ p' ∈ P, (#(B p') : ℝ)) = β at *
      generalize (#(B p) : ℝ) = bb at *
      generalize (X : ℝ) / q = A at *
      have key := sAr A (bb / p) V (W / 3 ^ s) bb (1 + β) ((1 + β) ^ s) Gn S G1 hGr
        (by rw [show W / 3 ^ s / 3 = W / 3 ^ (s + 1) by ring,
              show (1 + β) * (1 + β) ^ s = (1 + β) ^ (s + 1) by ring]; exact I1.1)
        (by rw [show W / 3 ^ s / 3 = W / 3 ^ (s + 1) by ring,
              show (1 + β) * (1 + β) ^ s = (1 + β) ^ (s + 1) by ring]; exact I1.2)
        (by rw [show A * (bb / p) * (V + W / 3 ^ s) + bb * (1 + β) ^ s =
              bb * (A / p * (V + W / 3 ^ s) + (1 + β) ^ s) by ring]; exact hsumU)
        (by rw [show A * (bb / p) * (V - W / 3 ^ s) - bb * (1 + β) ^ s =
              bb * (A / p * (V - W / 3 ^ s) - (1 + β) ^ s) by ring]; exact hsumL)
      rw [show (1 + 3 * (bb / p)) * W / 3 ^ (s + 1) = (1 + 3 * (bb / p)) * (W / 3 ^ s / 3) by ring,
        show 1 + (bb + β) = 1 + β + bb by ring]
      constructor
      · linarith [key.1]
      · linarith [key.2]


/-- The residues `r` modulo `p` with `r ^ n ≡ 1`. -/
def Bad (n p : ℕ) : Finset ℕ := {r ∈ range p | r ^ n % p = 1}

lemma mem_bad {n p r : ℕ} : r ∈ Bad n p ↔ r < p ∧ r ^ n % p = 1 := by
  simp [Bad]

lemma zpg (n p : ℕ) [Fact p.Prime] (hn : 0 < n) (x : ZMod p) (h : x ^ n = 1) :
    x ^ Nat.gcd n (p - 1) = 1 := by
  have h0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at h
    grind
  exact pow_gcd_eq_one.2 ⟨h, ZMod.pow_card_sub_one_eq_one h0⟩

lemma bcl (n p : ℕ) (hp : p.Prime) (hn : 0 < n) :
    #(Bad n p) ≤ Nat.gcd n (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hg : 0 < Nat.gcd n (p - 1) := Nat.gcd_pos_of_pos_left _ hn
  calc #(Bad n p) ≤ #(Polynomial.nthRootsFinset (Nat.gcd n (p - 1)) (1 : ZMod p)) := by
        refine card_le_card_of_injOn (fun r : ℕ => (r : ZMod p)) ?_ ?_
        · intro r hr
          have hr' := mem_bad.1 (mem_coe.1 hr)
          rw [mem_coe, Polynomial.mem_nthRootsFinset hg]
          refine zpg n p hn _ ?_
          have h1 : ((r ^ n : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
            rw [ZMod.natCast_eq_natCast_iff', hr'.2, Nat.mod_eq_of_lt hp.one_lt]
          simpa using h1
        · intro r hr r' hr' h
          have h1 := (mem_bad.1 (mem_coe.1 hr)).1
          have h2 := (mem_bad.1 (mem_coe.1 hr')).1
          have h3 := (ZMod.natCast_eq_natCast_iff' r r' p).1 h
          rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h3
    _ ≤ Multiset.card (Polynomial.nthRoots (Nat.gcd n (p - 1)) (1 : ZMod p)) := by
        rw [Polynomial.nthRootsFinset_def]
        exact Multiset.toFinset_card_le _
    _ ≤ Nat.gcd n (p - 1) := Polynomial.card_nthRoots _ _

lemma cpfl (N g : ℕ) (hN : 0 < N) (h : N < 2 ^ g) : #N.primeFactors < g := by
  have h1 : 2 ^ #N.primeFactors ≤ ∏ p ∈ N.primeFactors, p :=
    pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt (h1.trans h2) h)

lemma dtpg (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (hd : p ∣ 2 ^ n - 1) :
    p ∣ 2 ^ Nat.gcd n (p - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 : (2 : ZMod p) ^ n = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ n - 1) p).2 hd
    rw [Nat.cast_sub Nat.one_le_two_pow] at h
    grind
  have h2 := zpg n p hn 2 h1
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  exact sub_eq_zero.2 h2

lemma siil (g : ℕ) : ∑ m ∈ Icc 1 g, ((m : ℝ))⁻¹ ≤ 1 + log g := by
  have h := harmonic_le_one_add_log g
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  omega

lemma fsl (n g : ℕ) (hn : 0 < n) (hg : 0 < g) :
    ∑ p ∈ (2 ^ n - 1).primeFactors with Nat.gcd n (p - 1) = g, (g : ℝ) / ((p - 1 : ℕ) : ℝ) ≤
      2 + log g := by
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ,
      T = (Nat.primeFactors (2 ^ n - 1)).filter (fun p => Nat.gcd n (p - 1) = g) := ⟨_, rfl⟩
  rw [← hT]
  have h2g := Nat.one_lt_two_pow hg.ne'
  have hmem : ∀ p ∈ T,
      p.Prime ∧ g ∣ p - 1 ∧ 0 < p - 1 ∧ p ∣ 2 ^ g - 1 := by
    intro p hp
    rw [hT, mem_filter] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp.1
    refine ⟨hpp, hp.2 ▸ Nat.gcd_dvd_right _ _, Nat.sub_pos_of_lt hpp.one_lt, ?_⟩
    have := dtpg n p hn hpp (Nat.dvd_of_mem_primeFactors hp.1)
    rwa [hp.2] at this
  have hcard : #T ≤ g := by
    have hsub : T ⊆
        (2 ^ g - 1).primeFactors := by
      intro p hp
      have h := hmem p hp
      exact Nat.mem_primeFactors.2 ⟨h.1, h.2.2.2, by omega⟩
    have h2 : #(2 ^ g - 1).primeFactors < g :=
      cpfl _ _ (by omega) (by omega)
    exact (card_le_card hsub).trans h2.le
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hterm : ∀ p ∈ T,
      (g : ℝ) / ((p - 1 : ℕ) : ℝ) ≤
      (if (p - 1) / g ≤ g then (((p - 1) / g : ℕ) : ℝ)⁻¹ else 0) + (g : ℝ)⁻¹ := by
    intro p hp
    obtain ⟨-, hd, hpos, -⟩ := hmem p hp
    obtain ⟨m, hm⟩ := hd
    have hdiv : (p - 1) / g = m := by simp_all
    rw [hdiv, hm]
    push_cast
    have e : (g : ℝ) / (g * m) = (m : ℝ)⁻¹ := by field_simp
    rw [e]
    split_ifs with h
    · linarith [inv_pos.2 hg']
    · have h1 : (g : ℝ) ≤ m := by exact_mod_cast (not_le.1 h).le
      have h2 := inv_anti₀ hg' h1
      linarith
  have hinj : Set.InjOn (fun p : ℕ => (p - 1) / g)
      (T : Set ℕ) := by
    intro p hp p' hp' h
    obtain ⟨-, hd, hpos, -⟩ := hmem p (mem_coe.1 hp)
    obtain ⟨-, hd', hpos', -⟩ := hmem p' (mem_coe.1 hp')
    have h1 := Nat.div_mul_cancel hd
    have h2 := Nat.div_mul_cancel hd'
    have h3 : (p - 1) / g = (p' - 1) / g := h
    rw [h3] at h1
    have h4 : p - 1 = p' - 1 := h1.symm.trans h2
    omega
  have himg : ∑ p ∈ T,
      (if (p - 1) / g ≤ g then (((p - 1) / g : ℕ) : ℝ)⁻¹ else 0) =
      ∑ m ∈ T.image
        (fun p : ℕ => (p - 1) / g), (if m ≤ g then ((m : ℝ))⁻¹ else 0) :=
    (sum_image (f := fun m : ℕ => if m ≤ g then ((m : ℝ))⁻¹ else 0) hinj).symm
  calc ∑ p ∈ T, (g : ℝ) / ((p - 1 : ℕ) : ℝ)
      ≤ ∑ p ∈ T,
          ((if (p - 1) / g ≤ g then (((p - 1) / g : ℕ) : ℝ)⁻¹ else 0) + (g : ℝ)⁻¹) :=
        sum_le_sum hterm
    _ = ∑ p ∈ T,
          (if (p - 1) / g ≤ g then (((p - 1) / g : ℕ) : ℝ)⁻¹ else 0) +
          #T * (g : ℝ)⁻¹ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ (1 + log g) + 1 := by
        refine add_le_add ?_ ?_
        · rw [himg, ← sum_filter]
          refine (sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (siil g)
          · intro m hm
            rw [mem_filter, mem_image] at hm
            obtain ⟨⟨p, hp, rfl⟩, hle⟩ := hm
            obtain ⟨-, hd, hpos, -⟩ := hmem p hp
            rw [mem_Icc]
            exact ⟨Nat.div_pos (Nat.le_of_dvd hpos hd) hg, hle⟩
          · simp
        · have h1 : (#T : ℝ) ≤ g := by
            exact_mod_cast hcard
          calc (#T : ℝ) * (g : ℝ)⁻¹
              ≤ g * (g : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_pos.2 hg').le
            _ = 1 := mul_inv_cancel₀ hg'.ne'
    _ = 2 + log g := by ring

lemma sgl (n : ℕ) (hn : 0 < n) :
    ∑ p ∈ (2 ^ n - 1).primeFactors, (Nat.gcd n (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ) ≤
      #n.divisors * (2 + log n) := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ => Nat.gcd n (p - 1)) (t := n.divisors)
    (fun p _ => Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left _ _, hn.ne'⟩)]
  calc _ ≤ ∑ g ∈ n.divisors, (2 + log n) := by
        refine sum_le_sum fun g hg => ?_
        have hgd := Nat.mem_divisors.1 hg
        have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgd.1 hn
        have h1 : ∑ p ∈ (2 ^ n - 1).primeFactors with Nat.gcd n (p - 1) = g,
            (Nat.gcd n (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ) =
            ∑ p ∈ (2 ^ n - 1).primeFactors with Nat.gcd n (p - 1) = g,
            (g : ℝ) / ((p - 1 : ℕ) : ℝ) :=
          sum_congr rfl fun p hp => by grind
        rw [h1]
        refine (fsl n g hn hg0).trans ?_
        have h2 : log g ≤ log n :=
          log_le_log (by exact_mod_cast hg0) (by exact_mod_cast Nat.le_of_dvd hn hgd.1)
        linarith
    _ = #n.divisors * (2 + log n) := by rw [sum_const, nsmul_eq_mul]

lemma entml (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    exp (-(2 * y)) ≤ 1 - y := by
  have h2 : 1 + 2 * y ≤ exp (2 * y) := by linarith [add_one_le_exp (2 * y)]
  have h3 : (0 : ℝ) < 1 + 2 * y := by linarith
  rw [exp_neg]
  calc (exp (2 * y))⁻¹ ≤ (1 + 2 * y)⁻¹ := inv_anti₀ h3 h2
    _ ≤ 1 - y := by
      rw [inv_eq_one_div, div_le_iff₀ h3]
      nlinarith

lemma pTm (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    exp (-(log ((n : ℝ) + 1) + 2) *
        ((Nat.gcd n (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ))) ≤ 1 - (#(Bad n p) : ℝ) / p ∧
      1 + 3 * ((#(Bad n p) : ℝ) / p) ≤
        exp (3 * ((Nat.gcd n (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ))) := by
  have hb := bcl n p hp hn
  have hgd : Nat.gcd n (p - 1) ∣ p - 1 := Nat.gcd_dvd_right _ _
  have hgn : Nat.gcd n (p - 1) ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)
  have hP1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hgle : Nat.gcd n (p - 1) ≤ p - 1 := Nat.le_of_dvd hP1 hgd
  have hpc : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hp.one_lt.le]
    simp
  generalize Nat.gcd n (p - 1) = gg at *
  generalize #(Bad n p) = b at *
  generalize p - 1 = P1 at *
  have hbR : (b : ℝ) ≤ gg := by exact_mod_cast hb
  have hgR : (gg : ℝ) ≤ P1 := by exact_mod_cast hgle
  have hP1R : (0 : ℝ) < P1 := by exact_mod_cast hP1
  have hp0 : (0 : ℝ) < p := by grind
  have hy0 : 0 ≤ (gg : ℝ) / P1 := by positivity
  have hxy : (b : ℝ) / p ≤ (gg : ℝ) / P1 := by
    rw [div_le_div_iff₀ hp0 hP1R, hpc]
    nlinarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  refine ⟨?_, ?_⟩
  · rcases hgle.eq_or_lt with heq | hlt
    · have hy1 : (gg : ℝ) / P1 = 1 := by
        rw [heq]
        exact div_self hP1R.ne'
      rw [hy1, mul_one]
      have hpn : (p : ℝ) ≤ n + 1 := by
        rw [hpc]
        have h1 : (P1 : ℝ) ≤ n := by
          rw [← heq]
          exact_mod_cast hgn
        linarith
      have h1 : exp (-(log ((n : ℝ) + 1) + 2)) ≤ 1 / ((n : ℝ) + 1) := by
        rw [neg_add, exp_add, exp_neg, exp_log (by linarith), one_div]
        have h2 : exp (-2) ≤ 1 := exp_le_one_iff.2 (by norm_num)
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.2 (by linarith)
        nlinarith
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / p := one_div_le_one_div_of_le hp0 hpn
      have h3 : 1 / (p : ℝ) ≤ 1 - b / p := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hp0, hpc]
        linarith
      exact h1.trans (h2.trans h3)
    · obtain ⟨m, hm⟩ := hgd
      have hm2 : 2 ≤ m := by
        rcases m with _ | _ | m
        · omega
        · omega
        · omega
      have h2g : 2 * gg ≤ P1 := by
        calc 2 * gg = gg * 2 := by ring
          _ ≤ gg * m := Nat.mul_le_mul_left _ hm2
          _ = P1 := hm.symm
      have hy : (gg : ℝ) / P1 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hP1R (by norm_num)]
        have h1 : ((2 * gg : ℕ) : ℝ) ≤ P1 := by exact_mod_cast h2g
        grind
      have h1 := entml _ hy0 hy
      have h2 : exp (-(log ((n : ℝ) + 1) + 2) * ((gg : ℝ) / P1)) ≤
          exp (-(2 * ((gg : ℝ) / P1))) := by
        apply exp_le_exp.2
        nlinarith
      linarith
  · have h1 := add_one_le_exp (3 * ((gg : ℝ) / P1))
    linarith

lemma pBd (n : ℕ) (hn : 0 < n) :
    exp (-(log ((n : ℝ) + 1) + 2) * ((#n.divisors : ℝ) * (2 + log (n : ℝ)))) ≤
        ∏ p ∈ (2 ^ n - 1).primeFactors, (1 - (#(Bad n p) : ℝ) / p) ∧
      ∏ p ∈ (2 ^ n - 1).primeFactors, (1 + 3 * ((#(Bad n p) : ℝ) / p)) ≤
        exp (3 * ((#n.divisors : ℝ) * (2 + log (n : ℝ)))) := by
  have hsum := sgl n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  constructor
  · refine le_trans ?_ (Finset.prod_le_prod (fun _ _ => (exp_pos _).le)
      fun p hp => (pTm n p hn (Nat.prime_of_mem_primeFactors hp)).1)
    rw [← exp_sum, ← mul_sum]
    exact exp_le_exp.2 (mul_le_mul_of_nonpos_left hsum (by linarith))
  · calc ∏ p ∈ (2 ^ n - 1).primeFactors, (1 + 3 * ((#(Bad n p) : ℝ) / p))
        ≤ ∏ p ∈ (2 ^ n - 1).primeFactors,
            exp (3 * ((Nat.gcd n (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ))) :=
          Finset.prod_le_prod (fun p _ => by positivity)
            fun p hp => (pTm n p hn (Nat.prime_of_mem_primeFactors hp)).2
      _ = exp (3 * ∑ p ∈ (2 ^ n - 1).primeFactors,
            (Nat.gcd n (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
          rw [mul_sum, exp_sum]
      _ ≤ exp (3 * ((#n.divisors : ℝ) * (2 + log (n : ℝ)))) :=
          exp_le_exp.2 (by linarith)

lemma sbl (n : ℕ) (hn : 0 < n) :
    ∑ p ∈ (2 ^ n - 1).primeFactors, (#(Bad n p) : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h2n := Nat.one_lt_two_pow hn.ne'
  have h1 : #(2 ^ n - 1).primeFactors ≤ n :=
    (cpfl _ _ (by omega) (by omega)).le
  calc ∑ p ∈ (2 ^ n - 1).primeFactors, (#(Bad n p) : ℝ)
      ≤ ∑ _p ∈ (2 ^ n - 1).primeFactors, (n : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have h := (bcl n p (Nat.prime_of_mem_primeFactors hp) hn).trans
          (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _))
        exact_mod_cast h
    _ = #(2 ^ n - 1).primeFactors * (n : ℝ) := by simp
    _ ≤ n * n := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg n)
    _ = (n : ℝ) ^ 2 := by ring

lemma K_lt (n X : ℕ) (hn : 2 ≤ n)
    (hG : 2 ≤ #{k ∈ range X | ∀ p ∈ (2 ^ n - 1).primeFactors, k % p ∉ Bad n p}) :
    Erdos820.K n < X := by
  have h4 : 4 ≤ 2 ^ n :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨k, hk, hk2⟩ : ∃ k : ℕ, k ∈ (range X).filter
      (fun k : ℕ => ∀ p ∈ Nat.primeFactors (2 ^ n - 1), k % p ∉ Bad n p) ∧ 2 ≤ k := by
    by_contra hcon0
    have hcon : ∀ k : ℕ, k ∈ (range X).filter
        (fun k : ℕ => ∀ p ∈ Nat.primeFactors (2 ^ n - 1), k % p ∉ Bad n p) → k < 2 :=
      fun k hk => lt_of_not_ge fun h => hcon0 ⟨k, hk, h⟩
    have hsub : (range X).filter
        (fun k : ℕ => ∀ p ∈ Nat.primeFactors (2 ^ n - 1), k % p ∉ Bad n p) ⊆ {0} := by
      intro k hk
      have hk2 := hcon k hk
      rw [mem_singleton]
      by_contra hk0
      have hk1 : k = 1 := by omega
      subst hk1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show 2 ^ n - 1 ≠ 1 by omega)
      have hpm : p ∈ (2 ^ n - 1).primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpd, by omega⟩
      refine (mem_filter.1 hk).2 p hpm ?_
      rw [mem_bad, Nat.mod_eq_of_lt hp.one_lt, one_pow, Nat.mod_eq_of_lt hp.one_lt]
      exact ⟨hp.one_lt, rfl⟩
    have hc := card_le_card hsub
    rw [card_singleton] at hc
    omega
  rw [mem_filter, mem_range] at hk
  have hcop : Nat.Coprime (k ^ n - 1) (2 ^ n - 1) := by
    refine Nat.coprime_of_dvd fun p hp hpk hp2 => ?_
    have hpm : p ∈ (2 ^ n - 1).primeFactors := Nat.mem_primeFactors.2 ⟨hp, hp2, by omega⟩
    refine hk.2 p hpm ?_
    rw [mem_bad]
    refine ⟨Nat.mod_lt _ hp.pos, ?_⟩
    have hk1 : 1 ≤ k ^ n := Nat.one_le_pow _ _ (by omega)
    have hmod : 1 ≡ k ^ n [MOD p] := (Nat.modEq_iff_dvd' hk1).2 hpk
    have hmod' : k ^ n % p = 1 % p := hmod.symm
    rw [← Nat.pow_mod, hmod', Nat.mod_eq_of_lt hp.one_lt]
  have hK : Erdos820.K n ≤ k := by
    unfold Erdos820.K
    exact Nat.sInf_le ⟨hk2, hcop⟩
  exact lt_of_le_of_lt hK hk.1

lemma K_lt_of (n s X : ℕ) (hn : 2 ≤ n) (Λ T : ℝ) (hΛ : Λ = log ((n : ℝ) + 1) + 2)
    (hT : T = (#n.divisors : ℝ) * (2 + log (n : ℝ)))
    (hs : 2 * exp ((Λ + 3) * T) ≤ 3 ^ s)
    (hX : 2 * ((1 + (n : ℝ) ^ 2) ^ s + 2) * exp (Λ * T) ≤ X) :
    Erdos820.K n < X := by
  have hn0 : 0 < n := by omega
  apply K_lt n X hn
  obtain ⟨hV, hW⟩ := pBd n hn0
  have hβ := sbl n hn0
  have hβ0 : (0 : ℝ) ≤ ∑ p ∈ (2 ^ n - 1).primeFactors, (#(Bad n p) : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hsv := (sAx X (Bad n) s (2 ^ n - 1).primeFactors
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,
      fun r hr => mem_range.2 (mem_bad.1 hr).1⟩)
    1 0 one_pos (fun p _ => Nat.coprime_one_left p)).1
  have hset : {k ∈ range X | k ≡ 0 [MOD 1] ∧ ∀ p ∈ (2 ^ n - 1).primeFactors, k % p ∉ Bad n p} =
      {k ∈ range X | ∀ p ∈ (2 ^ n - 1).primeFactors, k % p ∉ Bad n p} := by
    ext k
    simp [Nat.modEq_one]
  rw [hset] at hsv
  simp only [Nat.cast_one, div_one] at hsv
  rw [← hΛ, ← hT] at hV
  rw [← hT] at hW
  generalize (∏ p ∈ (2 ^ n - 1).primeFactors, (1 - (#(Bad n p) : ℝ) / p)) = V at *
  generalize (∏ p ∈ (2 ^ n - 1).primeFactors, (1 + 3 * ((#(Bad n p) : ℝ) / p))) = W at *
  generalize (∑ p ∈ (2 ^ n - 1).primeFactors, (#(Bad n p) : ℝ)) = β at *
  have hE : 0 < exp (Λ * T) := exp_pos _
  have hV' : (exp (Λ * T))⁻¹ ≤ V := by
    rw [← exp_neg]
    grind
  have hs' : 2 * (exp (Λ * T) * exp (3 * T)) ≤ 3 ^ s := by
    rw [← exp_add, show Λ * T + 3 * T = (Λ + 3) * T by ring]
    omega
  have h3s : (0 : ℝ) < 3 ^ s := by positivity
  have hWs : W / 3 ^ s ≤ (exp (Λ * T))⁻¹ / 2 := by
    rw [div_le_iff₀ h3s]
    calc W ≤ exp (3 * T) := hW
      _ = (exp (Λ * T))⁻¹ / 2 * (2 * (exp (Λ * T) * exp (3 * T))) := by grind
      _ ≤ (exp (Λ * T))⁻¹ / 2 * 3 ^ s :=
        mul_le_mul_of_nonneg_left hs' (by positivity)
  have hpow : (1 + β) ^ s ≤ (1 + (n : ℝ) ^ 2) ^ s :=
    pow_le_pow_left₀ (by linarith) (by linarith) s
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hmain : (1 + (n : ℝ) ^ 2) ^ s + 2 ≤ X * (V - W / 3 ^ s) := by
    calc (1 + (n : ℝ) ^ 2) ^ s + 2
        = 2 * ((1 + (n : ℝ) ^ 2) ^ s + 2) * exp (Λ * T) *
            ((exp (Λ * T))⁻¹ / 2) := by
          field_simp
      _ ≤ X * ((exp (Λ * T))⁻¹ / 2) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ ≤ X * (V - W / 3 ^ s) := mul_le_mul_of_nonneg_left (by linarith) hX0
  have hfin : (2 : ℝ) ≤
      (#{k ∈ range X | ∀ p ∈ (2 ^ n - 1).primeFactors, k % p ∉ Bad n p} : ℝ) := by
    linarith
  exact_mod_cast hfin

/-- An explicit bound: `K n ≤ exp (90 d(n) (log n)^3)` for `n ≥ 3`. -/
lemma K_bound : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
    (Erdos820.K n : ℝ) ≤ exp (C * (n.divisors.card : ℝ) * log (n : ℝ) ^ 3) := by
  refine ⟨90, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = log (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (n.divisors.card : ℝ) := ⟨_, rfl⟩
  rw [← hD, ← hL]
  have hL1 : 1 ≤ L := by
    rw [hL, le_log_iff_exp_le hn0]
    linarith [exp_one_lt_d9]
  have hD1 : 1 ≤ D := by aesop
  have hΛ0 : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ, Λ = log ((n : ℝ) + 1) + 2 := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T, T = D * (2 + L) := ⟨_, rfl⟩
  have hΛ4 : Λ ≤ 4 * L := by
    have h1 : log ((n : ℝ) + 1) ≤ log ((n : ℝ) ^ 2) :=
      log_le_log (by linarith) (by nlinarith)
    rw [log_pow] at h1
    grind
  have hΛ2 : 2 ≤ Λ := by grind
  have hT0 : 0 ≤ T := by nlinarith
  have hT : T ≤ 3 * (D * L) := by nlinarith
  have hDL2 : 1 ≤ D * L ^ 2 := one_le_mul_of_one_le_of_one_le hD1 (one_le_pow₀ hL1)
  have hu : D * L ^ 2 ≤ D * L ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) (by linarith)
  have hΛT : Λ * T ≤ 12 * (D * L ^ 2) := by nlinarith
  have hA0 : 0 ≤ (Λ + 3) * T := mul_nonneg (by linarith) hT0
  obtain ⟨s, hsdef⟩ : ∃ s, s = ⌈(Λ + 3) * T⌉₊ + 1 := ⟨_, rfl⟩
  have hs1 : (Λ + 3) * T + 1 ≤ s := by
    rw [hsdef]
    push_cast
    linarith [Nat.le_ceil ((Λ + 3) * T)]
  have hs2 : (s : ℝ) ≤ (Λ + 3) * T + 2 := by
    rw [hsdef]
    push_cast
    linarith [Nat.ceil_lt_add_one hA0]
  have hs : 2 * exp ((Λ + 3) * T) ≤ 3 ^ s := by
    calc 2 * exp ((Λ + 3) * T) ≤ exp 1 * exp ((Λ + 3) * T) :=
          mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1]) (exp_pos _).le
      _ = exp ((Λ + 3) * T + 1) := by rw [← exp_add, add_comm]
      _ ≤ exp (s : ℝ) := exp_le_exp.2 hs1
      _ = exp 1 ^ s := by simp
      _ ≤ 3 ^ s := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9]) s
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = 2 * ((1 + (n : ℝ) ^ 2) ^ s + 2) * exp (Λ * T) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by
    rw [hZdef]
    positivity
  have hK : Erdos820.K n < ⌈Z⌉₊ :=
    K_lt_of n s ⌈Z⌉₊ (by omega) Λ T hΛdef (by rw [hTdef, hD, hL]) hs
      (by rw [← hZdef]; exact Nat.le_ceil Z)
  have hKZ : (Erdos820.K n : ℝ) ≤ Z := by
    have h1 : (Erdos820.K n : ℝ) + 1 ≤ ⌈Z⌉₊ := by exact_mod_cast hK
    linarith [Nat.ceil_lt_add_one hZ0]
  refine hKZ.trans ?_
  have hpow : (1 + (n : ℝ) ^ 2) ^ s ≤ exp (69 * (D * L ^ 3)) := by
    have h1 : 1 + (n : ℝ) ^ 2 ≤ exp (3 * L) := by
      have h2 : exp (3 * L) = (n : ℝ) ^ 3 := by
        rw [show (3 : ℝ) * L = (3 : ℕ) * L by norm_num, exp_nat_mul, hL, exp_log hn0]
      nlinarith
    calc (1 + (n : ℝ) ^ 2) ^ s ≤ exp (3 * L) ^ s := pow_le_pow_left₀ (by positivity) h1 s
      _ = exp (s * (3 * L)) := (exp_nat_mul _ _).symm
      _ ≤ exp (69 * (D * L ^ 3)) := by
        apply exp_le_exp.2
        nlinarith
  have hE : exp (Λ * T) ≤ exp (12 * (D * L ^ 3)) := exp_le_exp.2 (by linarith)
  have h69 : 1 ≤ exp (69 * (D * L ^ 3)) := one_le_exp (by linarith)
  rw [hZdef]
  calc 2 * ((1 + (n : ℝ) ^ 2) ^ s + 2) * exp (Λ * T)
      ≤ 2 * (3 * exp (69 * (D * L ^ 3))) * exp (12 * (D * L ^ 3)) :=
        mul_le_mul (by linarith) hE (exp_pos _).le (by positivity)
    _ = 6 * exp (81 * (D * L ^ 3)) := by
        rw [show 81 * (D * L ^ 3) = 69 * (D * L ^ 3) + 12 * (D * L ^ 3) by ring, exp_add]
        ring
    _ ≤ exp 5 * exp (81 * (D * L ^ 3)) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 5]) (exp_pos _).le
    _ = exp (5 + 81 * (D * L ^ 3)) := (exp_add _ _).symm
    _ ≤ exp (90 * D * L ^ 3) := exp_le_exp.2 (by nlinarith)

lemma dles (n : ℕ) (hn : n ≠ 0) :
    log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p := by
  have h : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  conv_lhs => rw [h]
  rw [log_prod]
  · simp
  · aesop

lemma dtl (n : ℕ) (hn : n ≠ 0) (Y : ℕ) (hY : 0 < log Y) (p : ℕ) (hp : p.Prime) :
    log ((n.factorization p : ℝ) + 1) ≤
      (if p < Y then log (1 + log n / log 2) else 0) +
        (n.factorization p : ℝ) * log p * (log 2 / log Y) := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlp : log 2 ≤ log p := log_le_log (by norm_num) hp2
  have ha0 : (0 : ℝ) ≤ n.factorization p := Nat.cast_nonneg _
  have hY0 : (0 : ℝ) < Y := by
    rcases Nat.eq_zero_or_pos Y with h | h
    · aesop
    · exact_mod_cast h
  split_ifs with h
  · have h1 : (n.factorization p : ℝ) * log p ≤ log n := by
      have h2 : ((p : ℝ) ^ n.factorization p) ≤ n := by exact_mod_cast Nat.ordProj_le p hn
      have h3 := log_le_log (by positivity) h2
      rwa [log_pow] at h3
    have h4 : (n.factorization p : ℝ) ≤ log n / log 2 := by
      rw [le_div_iff₀ hl2]
      nlinarith
    have h5 : log ((n.factorization p : ℝ) + 1) ≤ log (1 + log n / log 2) :=
      log_le_log (by positivity) (by linarith)
    have h6 : 0 ≤ (n.factorization p : ℝ) * log p * (log 2 / log Y) :=
      mul_nonneg (mul_nonneg ha0 (hl2.le.trans hlp)) (div_nonneg hl2.le hY.le)
    linarith
  · have hYp : (Y : ℝ) ≤ p := by exact_mod_cast not_lt.1 h
    have h1 : log Y ≤ log p := log_le_log hY0 hYp
    have h2 : (n.factorization p : ℝ) + 1 ≤ 2 ^ n.factorization p := by
      exact_mod_cast Nat.succ_le_of_lt (n.factorization p).lt_two_pow_self
    have h3 : log ((n.factorization p : ℝ) + 1) ≤ n.factorization p * log 2 := by
      have h := log_le_log (by positivity) h2
      rwa [log_pow] at h
    have h4 : (n.factorization p : ℝ) * log 2 ≤
        n.factorization p * log p * (log 2 / log Y) := by
      rw [show (n.factorization p : ℝ) * log p * (log 2 / log Y) =
        n.factorization p * log 2 * (log p / log Y) by ring]
      have h5 : 1 ≤ log p / log Y := by rwa [le_div_iff₀ hY, one_mul]
      nlinarith [mul_nonneg ha0 hl2.le]
    linarith

lemma dlcl (n : ℕ) (hn : n ≠ 0) (Y : ℕ) (hY : 0 < log Y) :
    log (n.divisors.card : ℝ) ≤
      Y * log (1 + log n / log 2) + log 2 / log Y * log n := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hM : 0 ≤ log (1 + log n / log 2) := by
    apply log_nonneg
    have h := div_nonneg (log_natCast_nonneg n) hl2.le
    grind
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    simp
  have hfilter : (#(n.primeFactors.filter (· < Y)) : ℝ) ≤ Y := by
    have h := card_le_card (s := n.primeFactors.filter (· < Y)) (t := range Y)
      (fun p hp => mem_range.2 (mem_filter.1 hp).2)
    rw [card_range] at h
    exact_mod_cast h
  rw [hcard, log_prod (fun p _ => by positivity)]
  calc ∑ p ∈ n.primeFactors, log ((n.factorization p : ℝ) + 1)
      ≤ ∑ p ∈ n.primeFactors,
          ((if p < Y then log (1 + log n / log 2) else 0) +
            (n.factorization p : ℝ) * log p * (log 2 / log Y)) :=
        sum_le_sum fun p hp => dtl n hn Y hY p (Nat.prime_of_mem_primeFactors hp)
    _ = #(n.primeFactors.filter (· < Y)) * log (1 + log n / log 2) +
          log n * (log 2 / log Y) := by
        rw [sum_add_distrib, ← sum_mul, ← dles n hn, ← sum_filter,
          sum_const, nsmul_eq_mul]
    _ ≤ Y * log (1 + log n / log 2) + log 2 / log Y * log n := by nlinarith

lemma dAn (L : ℝ) (hL : 3 ≤ L) :
    ∃ Y : ℕ, 0 < log Y ∧
      Y * log (1 + L / log 2) + log 2 / log Y * L ≤ 34 * L / log L := by
  have hL0 : 0 < L := by linarith
  have hx1 : 1 ≤ log L := by
    rw [le_log_iff_exp_le hL0]
    have h := exp_one_lt_d9
    grind
  have hrr : exp (log L / 2) * exp (log L / 2) = L := by
    rw [← exp_add, add_halves, exp_log hL0]
  have hr1 : 1 ≤ exp (log L / 2) := one_le_exp (by linarith)
  have hrx : log L ^ 2 ≤ 8 * exp (log L / 2) := by
    have h := quadratic_le_exp_of_nonneg (show 0 ≤ log L / 2 by linarith)
    grind
  have hl2 : 1 / 2 ≤ log 2 := by
    have h := log_two_gt_d9
    grind
  have hl2' : log 2 ≤ 1 := by
    have h := log_two_lt_d9
    grind
  have hYr : exp (log L / 2) ≤ (⌈exp (log L / 2)⌉₊ : ℝ) := Nat.le_ceil _
  have hYr2 : (⌈exp (log L / 2)⌉₊ : ℝ) ≤ 2 * exp (log L / 2) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ exp (log L / 2) by linarith)
    grind
  have hlogY : log L / 2 ≤ log (⌈exp (log L / 2)⌉₊ : ℝ) := by
    have h := log_le_log (by linarith) hYr
    rwa [log_exp] at h
  have hM0 : 0 ≤ log (1 + L / log 2) := by
    apply log_nonneg
    have h := div_nonneg hL0.le (by linarith : (0 : ℝ) ≤ log 2)
    grind
  have hM : log (1 + L / log 2) ≤ 2 * log L := by
    have h0 : L / log 2 ≤ 2 * L := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h1 : 1 + L / log 2 ≤ L ^ 2 := by nlinarith
    have h1' : 0 < 1 + L / log 2 := by positivity
    have h2 := log_le_log h1' h1
    rw [log_pow] at h2
    omega
  refine ⟨⌈exp (log L / 2)⌉₊, by linarith, ?_⟩
  generalize (⌈exp (log L / 2)⌉₊ : ℝ) = Y at *
  generalize exp (log L / 2) = r at *
  generalize log (1 + L / log 2) = M at *
  generalize log L = x at *
  have hT1 : Y * M ≤ 32 * L / x := by
    rw [le_div_iff₀ (by linarith)]
    have h : Y * M ≤ 2 * r * (2 * x) := mul_le_mul hYr2 hM hM0 (by linarith)
    nlinarith
  have hT2 : log 2 / log Y * L ≤ 2 * L / x := by
    have h : log 2 / log Y ≤ 2 / x := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    calc log 2 / log Y * L ≤ 2 / x * L := mul_le_mul_of_nonneg_right h hL0.le
      _ = 2 * L / x := by ring
  have hsum : 34 * L / x = 32 * L / x + 2 * L / x := by ring
  linarith

/-- The number of divisors of `n` is at most `n ^ (34 / log (log n))` for large `n`. -/
lemma dBd : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
    (n.divisors.card : ℝ) ≤ (n : ℝ) ^ (C / log (log (n : ℝ))) := by
  refine ⟨34, ?_⟩
  have h := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
  filter_upwards [h, Filter.eventually_gt_atTop 0] with n hn hn0
  simp only [Function.comp] at hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨Y, hY, hYb⟩ := dAn (log n) hn
  have hlog := dlcl n hn0.ne' Y hY
  have hd : (0 : ℝ) < n.divisors.card := by aesop
  rw [rpow_def_of_pos hnpos, ← log_le_iff_le_exp hd]
  calc log (n.divisors.card : ℝ)
      ≤ Y * log (1 + log n / log 2) + log 2 / log Y * log n := hlog
    _ ≤ 34 * log n / log (log n) := hYb
    _ = log n * (34 / log (log n)) := by ring

section Asymptotics

open Filter

lemma aAb (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ L : ℝ in atTop, C * L ^ 3 ≤ exp (L / log L) := by
  have cp : (0 : ℝ) < |log C| + 3 := by positivity
  have small := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (div_pos one_pos cp)
  filter_upwards [small, tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with L h l1 L0
  change ‖(log L) ^ (2 : ℝ)‖ ≤ 1 / (|log C| + 3) * ‖L ^ (1 : ℝ)‖ at h
  rw [rpow_two, rpow_one, norm_of_nonneg (sq_nonneg _),
    norm_of_nonneg L0.le] at h
  have sm : (|log C| + 3) * (log L) ^ 2 ≤ L := by
    calc
      _ ≤ (|log C| + 3) * (1 / (|log C| + 3) * L) :=
        mul_le_mul_of_nonneg_left h cp.le
      _ = L := by field_simp
  change 1 ≤ log L at l1
  have l0 : 0 < log L := by linarith
  have coeff : log C + 3 * log L ≤ (|log C| + 3) * log L := by
    have hh := le_mul_of_one_le_right (abs_nonneg (log C)) l1
    grind
  have C0 : 0 < C := by linarith
  have prodpos : 0 < C * L ^ 3 := by positivity
  rw [← log_le_log_iff prodpos (exp_pos _), log_exp,
    log_mul C0.ne' (by positivity), log_pow]
  apply (le_div_iff₀ l0).2
  calc
    _ ≤ (|log C| + 3) * log L * log L := by aesop
    _ = (|log C| + 3) * (log L) ^ 2 := by ring
    _ ≤ _ := sm

lemma main_of
    (h1 : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (n.divisors.card : ℝ) ≤ (n : ℝ) ^ (C / log (log (n : ℝ))))
    (h2 : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (Erdos820.K n : ℝ) ≤ exp (C * (n.divisors.card : ℝ) * log (n : ℝ) ^ 3)) :
    type_of% @Erdos820.erdos_820.variants.two_pow_upper := by
  obtain ⟨C1, h1⟩ := h1
  obtain ⟨C2, h2⟩ := h2
  refine ⟨max C1 0 + 1, by positivity, fun ε hε => ?_⟩
  have lim := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h1, h2, lim.eventually (aAb (max C2 1) (le_max_right _ _)),
    (tendsto_log_atTop.comp lim).eventually_ge_atTop 1, eventually_ge_atTop 3]
    with n hd hK habs hl hn
  simp only [Function.comp_apply] at habs hl
  have n1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have npos : (0 : ℝ) < n := by linarith
  have l0 : 0 < log (log (n : ℝ)) := by linarith
  have d0 : (0 : ℝ) ≤ (n.divisors.card : ℝ) := Nat.cast_nonneg _
  have hd' : (n.divisors.card : ℝ) ≤ (n : ℝ) ^ (max C1 0 / log (log (n : ℝ))) :=
    hd.trans (rpow_le_rpow_of_exponent_le n1.le
      (div_le_div_of_nonneg_right (le_max_left _ _) l0.le))
  have habs' : max C2 1 * log (n : ℝ) ^ 3 ≤
      (n : ℝ) ^ (1 / log (log (n : ℝ))) := by
    rw [rpow_def_of_pos npos, mul_one_div]
    exact habs
  refine lt_of_le_of_lt hK (exp_lt_exp.2 ?_)
  calc C2 * (n.divisors.card : ℝ) * log (n : ℝ) ^ 3
      ≤ max C2 1 * (n.divisors.card : ℝ) * log (n : ℝ) ^ 3 := by
        have := le_max_left C2 1
        gcongr
    _ = max C2 1 * log (n : ℝ) ^ 3 * (n.divisors.card : ℝ) := by ring
    _ ≤ (n : ℝ) ^ (1 / log (log (n : ℝ))) *
        (n : ℝ) ^ (max C1 0 / log (log (n : ℝ))) :=
        mul_le_mul habs' hd' d0 (rpow_nonneg npos.le _)
    _ = (n : ℝ) ^ ((1 + max C1 0) / log (log (n : ℝ))) := by
        rw [← rpow_add npos, add_div]
    _ < (n : ℝ) ^ ((max C1 0 + 1 + ε) / log (log (n : ℝ))) :=
        rpow_lt_rpow_of_exponent_lt n1 (div_lt_div_of_pos_right (by linarith) l0)

end Asymptotics

end E820

theorem OMA.solution : type_of% @Erdos820.erdos_820.variants.two_pow_upper :=
  E820.main_of E820.dBd E820.K_bound
