import OMAReductions.R_oeis_a328416_R1
import Mathlib


/-!
# Proof of `oeis-a328416.R1.H1`

Credit: @emirhanbakir
Thanks to @follperson for noting the odd-squarefree classification of `(ZMod m)ˣ ≅ C_2 × C_{2k}`
and the `k = 4` (`m = 32`) witness for `n = 1`.

For `n = 1`, `k = 4` gives `m = 32` as the unique solution (proved via `totient m = 16` and
counting elements of order dividing `2`). For every `n ∈ {0, 2, ..., 100}`, we provide an explicit
odd squarefree witness `k > 3` (given by its sorted list of prime factors), reduce `numSol k` to
an exact sum over complementary divisor splits of `k`, and verify all required primality claims
(via deduplicated squarefree Pocklington certificates stored in a 4-way lookup tree) and
compositeness claims (via explicit divisors / small prime trial division) inside Lean's kernel.
-/

namespace A328416Proof

open OMA.S_oeis_a328416

/-! ## Part 1: Modular arithmetic, small-prime trial division, and Pocklington primality -/

inductive QTree where
  | L (v : ℕ)
  | Q (a b c d : QTree)

def QTree.get : ℕ → QTree → ℕ → ℕ
  | _, QTree.L v, _ => v
  | 0, QTree.Q a _ _ _, _ => a.get 0 0
  | d + 1, QTree.Q a b c d', i =>
    match i % 4 with
    | 0 => a.get d (i / 4)
    | 1 => b.get d (i / 4)
    | 2 => c.get d (i / 4)
    | _ => d'.get d (i / 4)

def powMod4 : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, e, _, acc => if e == 0 then some acc else none
  | fuel + 1, b, e, m, acc =>
    if e == 0 then some acc
    else
      let b2 := (b * b) % m
      let acc' := match e % 4 with
        | 0 => acc
        | 1 => (acc * b) % m
        | 2 => (acc * b2) % m
        | _ => (acc * ((b2 * b) % m)) % m
      powMod4 fuel ((b2 * b2) % m) (e / 4) m acc'

lemma powMod4_sound :
    ∀ fuel b e m acc r, 1 < m → acc < m →
      powMod4 fuel b e m acc = some r → r = (acc * b ^ e) % m
  | 0, b, e, m, acc, r, _, hacc, h => by
    simp only [powMod4, beq_iff_eq] at h
    split_ifs at h with he
    · subst he
      have hr : acc = r := Option.some.inj h
      subst hr
      simp [Nat.mod_eq_of_lt hacc]
  | fuel + 1, b, e, m, acc, r, hm, hacc, h => by
    simp only [powMod4, beq_iff_eq] at h
    split_ifs at h with he
    · subst he
      have hr : acc = r := Option.some.inj h
      subst hr
      simp [Nat.mod_eq_of_lt hacc]
    · set b2 := (b * b) % m
      have hm0 : 0 < m := by omega
      have hmod4 : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by omega
      have hdiv : e = 4 * (e / 4) + e % 4 := (Nat.div_add_mod e 4).symm
      have hb2_mod : b2 % m = (b * b) % m := Nat.mod_mod _ _
      have hb4_base : (b2 * b2) % m = (b ^ 4) % m := by
        rw [Nat.mul_mod, hb2_mod, ← Nat.mul_mod]
        congr 1; ring
      have hb4 : ((b2 * b2) % m) ^ (e / 4) % m = (b ^ (4 * (e / 4))) % m := by
        rw [hb4_base, ← Nat.pow_mod, ← pow_mul]
      rcases hmod4 with h0 | h1 | h2 | h3
      · rw [h0] at h
        have ih := powMod4_sound fuel ((b2 * b2) % m) (e / 4) m acc r hm hacc h
        have heq : 4 * (e / 4) = e := by omega
        rw [ih, Nat.mul_mod, hb4, ← Nat.mul_mod, heq]
      · rw [h1] at h
        have ih := powMod4_sound fuel ((b2 * b2) % m) (e / 4) m ((acc * b) % m) r hm (Nat.mod_lt _ hm0) h
        have heq : 4 * (e / 4) + 1 = e := by omega
        rw [ih, Nat.mul_mod, Nat.mod_mod, hb4, ← Nat.mul_mod]
        rw [show acc * b * b ^ (4 * (e / 4)) = acc * b ^ (4 * (e / 4) + 1) by rw [pow_add, pow_one]; ring, heq]
      · rw [h2] at h
        have ih := powMod4_sound fuel ((b2 * b2) % m) (e / 4) m ((acc * b2) % m) r hm (Nat.mod_lt _ hm0) h
        have heq : 4 * (e / 4) + 2 = e := by omega
        rw [ih, Nat.mul_mod, Nat.mod_mod, hb4, ← Nat.mul_mod]
        have hstep : (acc * b2 * b ^ (4 * (e / 4))) % m = (acc * b ^ (4 * (e / 4) + 2)) % m := by
          calc (acc * b2 * b ^ (4 * (e / 4))) % m
              = ((acc * b2 % m) * (b ^ (4 * (e / 4)) % m)) % m := Nat.mul_mod _ _ _
            _ = ((acc % m * (b2 % m) % m) * (b ^ (4 * (e / 4)) % m)) % m := by rw [Nat.mul_mod acc b2]
            _ = ((acc % m * (b * b % m) % m) * (b ^ (4 * (e / 4)) % m)) % m := by rw [hb2_mod]
            _ = ((acc * (b * b) % m) * (b ^ (4 * (e / 4)) % m)) % m := by rw [← Nat.mul_mod acc (b * b)]
            _ = (acc * (b * b) * b ^ (4 * (e / 4))) % m := (Nat.mul_mod _ _ _).symm
            _ = (acc * b ^ (4 * (e / 4) + 2)) % m := by congr 1; rw [pow_add]; ring
        rw [hstep, heq]
      · rw [h3] at h
        have ih := powMod4_sound fuel ((b2 * b2) % m) (e / 4) m ((acc * ((b2 * b) % m)) % m) r hm (Nat.mod_lt _ hm0) h
        have heq : 4 * (e / 4) + 3 = e := by omega
        rw [ih, Nat.mul_mod, Nat.mod_mod, hb4, ← Nat.mul_mod]
        have hb3 : (b2 * b) % m = (b ^ 3) % m := by
          rw [Nat.mul_mod, hb2_mod, ← Nat.mul_mod]; congr 1; ring
        have hstep : (acc * ((b2 * b) % m) * b ^ (4 * (e / 4))) % m = (acc * b ^ (4 * (e / 4) + 3)) % m := by
          calc (acc * ((b2 * b) % m) * b ^ (4 * (e / 4))) % m
              = ((acc * ((b2 * b) % m) % m) * (b ^ (4 * (e / 4)) % m)) % m := Nat.mul_mod _ _ _
            _ = ((acc % m * ((b2 * b) % m % m) % m) * (b ^ (4 * (e / 4)) % m)) % m := by rw [Nat.mul_mod acc]
            _ = ((acc % m * (b ^ 3 % m) % m) * (b ^ (4 * (e / 4)) % m)) % m := by rw [hb3, Nat.mod_mod]
            _ = ((acc * b ^ 3 % m) * (b ^ (4 * (e / 4)) % m)) % m := by rw [← Nat.mul_mod acc (b ^ 3)]
            _ = (acc * b ^ 3 * b ^ (4 * (e / 4))) % m := (Nat.mul_mod _ _ _).symm
            _ = (acc * b ^ (4 * (e / 4) + 3)) % m := by congr 1; rw [pow_add]; ring
        rw [hstep, heq]

def hasSmall (v : ℕ) : Bool :=
  (3 < v && v % 3 == 0) || (5 < v && v % 5 == 0) || (7 < v && v % 7 == 0) ||
  (11 < v && v % 11 == 0) || (13 < v && v % 13 == 0) || (17 < v && v % 17 == 0) ||
  (19 < v && v % 19 == 0) || (23 < v && v % 23 == 0) || (29 < v && v % 29 == 0) ||
  (31 < v && v % 31 == 0) || (37 < v && v % 37 == 0) || (41 < v && v % 41 == 0) ||
  (43 < v && v % 43 == 0) || (47 < v && v % 47 == 0) || (53 < v && v % 53 == 0) ||
  (59 < v && v % 59 == 0) || (61 < v && v % 61 == 0) || (67 < v && v % 67 == 0) ||
  (71 < v && v % 71 == 0) || (73 < v && v % 73 == 0) || (79 < v && v % 79 == 0) ||
  (83 < v && v % 83 == 0) || (89 < v && v % 89 == 0) || (97 < v && v % 97 == 0)

def isDiv (f v : ℕ) : Bool := 1 < f && f < v && v % f == 0

lemma not_prime_of_isDiv {f v : ℕ} (h : isDiv f v = true) : ¬ v.Prime := by
  simp only [isDiv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hf1, hfv⟩, hdvd⟩ := h
  intro hp
  have hd : f ∣ v := Nat.dvd_of_mod_eq_zero hdvd
  rcases hp.eq_one_or_self_of_dvd f hd with rfl | rfl <;> omega

lemma not_prime_of_hasSmall {v : ℕ} (h : hasSmall v = true) : ¬ v.Prime := by
  have step : ∀ q : ℕ, 1 < q → (q < v && v % q == 0) = true → ¬ v.Prime := by
    intro q hq1 hq
    apply not_prime_of_isDiv (f := q)
    simp only [isDiv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq ⊢
    exact ⟨⟨hq1, hq.1⟩, hq.2⟩
  simp only [hasSmall, Bool.or_eq_true] at h
  repeat' rcases h with h | h
  all_goals exact step _ (by decide) h

def isSmallPrimeAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
    if n < d * d then true
    else if n % d == 0 then false
    else isSmallPrimeAux fuel n (d + 2)

def isSmallPrime (n : ℕ) : Bool :=
  if n == 2 then true
  else if n < 2 || n % 2 == 0 then false
  else isSmallPrimeAux 200 n 3

lemma isSmallPrimeAux_sound :
    ∀ fuel n d, 2 ≤ n → n % 2 = 1 → 3 ≤ d → d % 2 = 1 →
      (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) →
      isSmallPrimeAux fuel n d = true → n.Prime
  | 0, _, _, _, _, _, _, _, h => by simp [isSmallPrimeAux] at h
  | fuel + 1, n, d, hn, hodd, hd3, hdodd, hno, h => by
    simp only [isSmallPrimeAux, beq_iff_eq] at h
    split_ifs at h with hlt hdvd
    · rw [Nat.prime_def_lt']
      refine ⟨hn, fun m hm2 hmlt hm => ?_⟩
      have hm0 : 0 < m := by omega
      have hq : n / m ∣ n := Nat.div_dvd_of_dvd hm
      have hq_mul : m * (n / m) = n := Nat.mul_div_cancel' hm
      have hq2 : 2 ≤ n / m := by
        by_contra hlt2
        have hqpos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd (by omega) hm) hm0
        have : n / m = 1 := by omega
        rw [this, mul_one] at hq_mul
        omega
      by_cases hmd : m < d
      · exact hno m hm2 hmd hm
      · by_cases hqd : n / m < d
        · exact hno (n / m) hq2 hqd hq
        · have : d * d ≤ m * (n / m) := Nat.mul_le_mul (by omega) (by omega)
          omega
    · apply isSmallPrimeAux_sound fuel n (d + 2) hn hodd (by omega) (by omega) _ h
      intro k hk2 hkd hk
      by_cases h1 : k < d
      · exact hno k hk2 h1 hk
      · have : k = d ∨ k = d + 1 := by omega
        rcases this with rfl | rfl
        · exact hdvd (Nat.mod_eq_zero_of_dvd hk)
        · have h2 : 2 ∣ d + 1 := by omega
          have h2n : 2 ∣ n := dvd_trans h2 hk
          omega

lemma prime_of_isSmallPrime {n : ℕ} (h : isSmallPrime n = true) : n.Prime := by
  simp only [isSmallPrime, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  split_ifs at h with h2 hbad
  · subst h2; exact Nat.prime_two
  · push Not at hbad
    apply isSmallPrimeAux_sound 200 n 3 (by omega) (by omega) (by omega) (by omega) _ h
    intro k hk2 hk3 hk
    have : k = 2 := by omega
    subst this
    have : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hk
    omega

lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => absurd h hp.not_dvd_one
  | a :: as, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | has
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨q, hq, hpq⟩ := prime_dvd_list_prod hp as has
      exact ⟨q, by simp [hq], hpq⟩

def checkChain : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a < b && checkChain (b :: rest)

lemma chain_of_checkChain : ∀ l, checkChain l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := chain_of_checkChain (b :: rest) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨?_, List.pairwise_cons.mpr ih⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (ih.1 x hx)

def checkPockAux (v g : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | q :: qs, inv :: invs =>
    0 < q && (v - 1) % q == 0 && isSmallPrime q &&
    match powMod4 30 (g % v) ((v - 1) / q) v 1 with
    | some r => 1 < r && ((r - 1) * inv) % v == 1 && checkPockAux v g qs invs
    | none => false
  | _, _ => false

def checkPock (e : ℕ × List ℕ × ℕ × List ℕ) : Bool :=
  let (v, qs, g, invs) := e
  let F := qs.prod
  2 < v && 0 < g && v < F * F && checkChain qs && (v - 1) % F == 0 &&
  powMod4 30 (g % v) (v - 1) v 1 == some 1 &&
  checkPockAux v g qs invs

lemma checkPockAux_sound (v g : ℕ) (hv : 1 < v) :
    ∀ qs invs, checkPockAux v g qs invs = true →
      ∀ q ∈ qs, q.Prime ∧ q ∣ v - 1 ∧
        ∃ r inv, r = (g ^ ((v - 1) / q)) % v ∧ 1 < r ∧ ((r - 1) * inv) % v = 1
  | [], [], _, q, hq => by simp at hq
  | q :: qs, inv :: invs, h, x, hx => by
    simp only [checkPockAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hq0, hqdvd⟩, hqp⟩, hmatch⟩
    cases hpm : powMod4 30 (g % v) ((v - 1) / q) v 1 with
    | none => rw [hpm] at hmatch; simp at hmatch
    | some r =>
      rw [hpm] at hmatch
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmatch
      rcases hmatch with ⟨⟨hr1, hinv⟩, hrest⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨prime_of_isSmallPrime hqp, Nat.dvd_of_mod_eq_zero hqdvd, r, inv, ?_, hr1, hinv⟩
        have hsound := powMod4_sound 30 (g % v) ((v - 1) / x) v 1 r hv hv hpm
        rw [one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod] at hsound
        exact hsound
      · exact checkPockAux_sound v g hv qs invs hrest x hx
  | _ :: _, [], h, _, _ => by simp [checkPockAux] at h
  | [], _ :: _, h, _, _ => by simp [checkPockAux] at h

/-- Pocklington primality test for squarefree partial factorization `F = qs.prod` of `v - 1`. -/
lemma prime_of_checkPock {e : ℕ × List ℕ × ℕ × List ℕ} (h : checkPock e = true) : e.1.Prime := by
  rcases e with ⟨v, qs, g, invs⟩
  dsimp only [checkPock] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hv2, hg0⟩, hF2⟩, hchain⟩, hFdvd⟩, hpow⟩, haux⟩
  have hv1 : 1 < v := by omega
  have hpw : qs.Pairwise (· < ·) := chain_of_checkChain qs hchain
  have hnodup : qs.Nodup := hpw.imp (fun {a b} hab => ne_of_lt hab)
  have hqinfo := checkPockAux_sound v g hv1 qs invs haux
  have hgpow : (g ^ (v - 1)) % v = 1 := by
    have hsound := powMod4_sound 30 (g % v) (v - 1) v 1 1 hv1 hv1 hpow
    rw [one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod] at hsound
    exact hsound.symm
  by_contra hnp
  set p := v.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpv : p ∣ v := Nat.minFac_dvd v
  have hp2 : p * p ≤ v := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have : Fact p.Prime := ⟨hp⟩
  have hg_pow_p : ((g : ZMod p) ^ (v - 1)) = 1 := by
    have h1 : ((g ^ (v - 1) : ℕ) : ZMod p) = ((g ^ (v - 1) % v : ℕ) : ZMod p) := by
      have hdiv : v ∣ g ^ (v - 1) - g ^ (v - 1) % v := by
        have := Nat.div_add_mod (g ^ (v - 1)) v
        exact ⟨g ^ (v - 1) / v, by omega⟩
      have hle : g ^ (v - 1) % v ≤ g ^ (v - 1) := Nat.mod_le _ _
      have hp_dvd : p ∣ g ^ (v - 1) - g ^ (v - 1) % v := dvd_trans hpv hdiv
      have hcast : ((g ^ (v - 1) - g ^ (v - 1) % v : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
      rw [Nat.cast_sub hle] at hcast
      exact sub_eq_zero.mp hcast
    rw [← Nat.cast_pow, h1, hgpow, Nat.cast_one]
  set u : ZMod p := (g : ZMod p)
  have hu0 : u ≠ 0 := by
    intro h0
    have hv1pos : v - 1 ≠ 0 := by omega
    rw [h0, zero_pow hv1pos] at hg_pow_p
    exact zero_ne_one hg_pow_p
  have hord_dvd_v1 : orderOf u ∣ v - 1 := orderOf_dvd_of_pow_eq_one hg_pow_p
  have hord_dvd_p1 : orderOf u ∣ p - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one hu0
  have hq_dvd_ord : ∀ q ∈ qs, q ∣ orderOf u := by
    intro q hq
    obtain ⟨hqp, hqdvd, r, inv, hr_eq, hr1, hinv⟩ := hqinfo q hq
    have hnot : ¬ orderOf u ∣ (v - 1) / q := by
      intro hdiv
      have huq : u ^ ((v - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv
      have hr_mod : ((r : ℕ) : ZMod p) = 1 := by
        have hdiv_r : v ∣ g ^ ((v - 1) / q) - r := by
          rw [hr_eq]
          have := Nat.div_add_mod (g ^ ((v - 1) / q)) v
          exact ⟨g ^ ((v - 1) / q) / v, by omega⟩
        have hle_r : r ≤ g ^ ((v - 1) / q) := by rw [hr_eq]; exact Nat.mod_le _ _
        have hp_r : p ∣ g ^ ((v - 1) / q) - r := dvd_trans hpv hdiv_r
        have hcast : ((g ^ ((v - 1) / q) - r : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hp_r
        rw [Nat.cast_sub hle_r, Nat.cast_pow] at hcast
        have : u ^ ((v - 1) / q) = (r : ZMod p) := sub_eq_zero.mp hcast
        rw [← this, huq]
      have hp_r1 : p ∣ r - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 1 ≤ r), hr_mod, Nat.cast_one, sub_self]
      have hp_prod : p ∣ (r - 1) * inv := dvd_mul_of_dvd_left hp_r1 inv
      have hv_sub : v ∣ (r - 1) * inv - 1 := by
        have := Nat.div_add_mod ((r - 1) * inv) v
        rw [hinv] at this
        exact ⟨((r - 1) * inv) / v, by omega⟩
      have hp_sub : p ∣ (r - 1) * inv - 1 := dvd_trans hpv hv_sub
      have hpos_prod : 1 ≤ (r - 1) * inv := by
        by_contra h0
        have : (r - 1) * inv = 0 := by omega
        rw [this, Nat.zero_mod] at hinv; omega
      have hp_one : p ∣ 1 := (Nat.dvd_sub_iff_right hpos_prod hp_prod).mp hp_sub
      exact hp.not_dvd_one hp_one
    have hq_not_cop : ¬ Nat.Coprime (orderOf u) q := by
      intro hcop
      apply hnot
      have : orderOf u ∣ q * ((v - 1) / q) := by rwa [Nat.mul_div_cancel' hqdvd]
      exact hcop.dvd_of_dvd_mul_left this
    by_contra hndvd
    exact hq_not_cop (hqp.coprime_iff_not_dvd.mpr hndvd).symm
  have hprod_dvd : ∀ l : List ℕ, l.Nodup → (∀ q ∈ l, q.Prime ∧ q ∣ orderOf u) → l.prod ∣ orderOf u := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a as ih =>
      intro hnd hall
      rw [List.nodup_cons] at hnd
      have ha := hall a (by simp)
      have has := ih hnd.2 (fun q hq => hall q (by simp [hq]))
      have hcop : Nat.Coprime a as.prod := by
        rw [Nat.Prime.coprime_iff_not_dvd ha.1]
        intro hda
        obtain ⟨q, hq, haq⟩ := prime_dvd_list_prod ha.1 as hda
        have hqp := (hall q (by simp [hq])).1
        rcases hqp.eq_one_or_self_of_dvd a haq with h1 | rfl
        · exact ha.1.ne_one h1
        · exact hnd.1 hq
      rw [List.prod_cons]
      exact hcop.mul_dvd_of_dvd_of_dvd ha.2 has
  have hF_dvd_ord : qs.prod ∣ orderOf u :=
    hprod_dvd qs hnodup (fun q hq => ⟨(hqinfo q hq).1, hq_dvd_ord q hq⟩)
  have hF_dvd_p1 : qs.prod ∣ p - 1 := dvd_trans hF_dvd_ord hord_dvd_p1
  have hF_le : qs.prod ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hF_dvd_p1
  have : qs.prod * qs.prod ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ## Part 2: Group theory for `n = 1` (`k = 4`) and odd squarefree `k > 3` -/

lemma nat_card_units_eq_totient {m : ℕ} (hm : 0 < m) : Nat.card (ZMod m)ˣ = m.totient := by
  haveI : NeZero m := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

lemma mulEquiv_zmod_four : Nonempty ((ZMod 4)ˣ ≃* Multiplicative (ZMod 2)) := by
  let f : Multiplicative (ZMod 2) → (ZMod 4)ˣ := fun x =>
    if x.toAdd = 0 then 1 else Units.mkOfMulEqOne (3 : ZMod 4) 3 (by decide)
  have hf_mul : ∀ x y, f (x * y) = f x * f y := by decide
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · decide
    · intro y; revert y; decide
  exact ⟨(MulEquiv.ofBijective (MonoidHom.mk' f hf_mul) hf_bij).symm⟩

lemma mulEquiv_zmod_32 : Nonempty ((ZMod 32)ˣ ≃* Multiplicative (ZMod 2 × ZMod 8)) := by
  let u1 : (ZMod 32)ˣ := Units.mkOfMulEqOne 31 31 (by decide)
  let u5 : (ZMod 32)ˣ := Units.mkOfMulEqOne 5 13 (by decide)
  let f : Multiplicative (ZMod 2 × ZMod 8) → (ZMod 32)ˣ := fun x =>
    u1 ^ x.toAdd.1.val * u5 ^ x.toAdd.2.val
  have hf_mul : ∀ x y, f (x * y) = f x * f y := by decide
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · decide
    · intro y; revert y; decide
  exact ⟨(MulEquiv.ofBijective (MonoidHom.mk' f hf_mul) hf_bij).symm⟩

lemma nat_card_sq_eq_one_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card {x : G // x ^ 2 = 1} = Nat.card {y : H // y ^ 2 = 1} := by
  apply Nat.card_congr
  exact
    { toFun := fun ⟨x, hx⟩ => ⟨e x, by rw [← map_pow, hx, map_one]⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by rw [← map_pow, hy, map_one]⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨y, _⟩ => by ext; simp }

lemma prod_primeFactors_pow {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

lemma totient_prime_pow_dvd {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (_hpm : p ∣ m) :
    (p ^ (m.factorization p)).totient ∣ m.totient := by
  set e := m.factorization p
  have hpow : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hcop : Nat.Coprime (p ^ e) (m / p ^ e) :=
    (Nat.coprime_ordCompl hp (Nat.ne_of_gt hm)).pow_left e
  have hm_eq : p ^ e * (m / p ^ e) = m := Nat.mul_div_cancel' hpow
  rw [← hm_eq, Nat.totient_mul hcop]
  exact dvd_mul_right _ _

lemma totient_eq_16_mem {m : ℕ} (hm : 0 < m) (htot : m.totient = 16) :
    m = 17 ∨ m = 32 ∨ m = 34 ∨ m = 40 ∨ m = 48 ∨ m = 60 := by
  have hfac_bound : ∀ p : ℕ, p.Prime → p ∣ m →
      (p = 2 ∧ m.factorization 2 ≤ 5) ∨
      (p = 3 ∧ m.factorization 3 ≤ 1) ∨
      (p = 5 ∧ m.factorization 5 ≤ 1) ∨
      (p = 17 ∧ m.factorization 17 ≤ 1) := by
    intro p hp hpm
    have hdvd := totient_prime_pow_dvd hm hp hpm
    have he : 0 < m.factorization p := hp.factorization_pos_of_dvd (by omega) hpm
    rw [htot, Nat.totient_prime_pow hp he] at hdvd
    have hp1 : p - 1 ∣ 16 := dvd_trans (dvd_mul_left _ _) hdvd
    have hple : p ≤ 17 := by
      have := Nat.le_of_dvd (by omega) hp1
      omega
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 17 := by
      have : p ∈ (List.range 18).filter (fun q => q.Prime && 16 % (q - 1) == 0) := by
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨by omega, hp, Nat.mod_eq_zero_of_dvd hp1⟩
      have hlist : (List.range 18).filter (fun q => q.Prime && 16 % (q - 1) == 0) = [2, 3, 5, 17] := by decide
      rw [hlist] at this
      simpa using this
    rcases hp_cases with rfl | rfl | rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      by_contra hgt
      have h32 : 2 ^ 5 ∣ 2 ^ (m.factorization 2 - 1) := Nat.pow_dvd_pow 2 (by omega)
      have : 32 ∣ 16 := dvd_trans h32 (dvd_trans (dvd_mul_right _ _) hdvd)
      omega
    · right; left; refine ⟨rfl, ?_⟩
      by_contra hgt
      have h3 : 3 ^ 1 ∣ 3 ^ (m.factorization 3 - 1) := Nat.pow_dvd_pow 3 (by omega)
      have : 3 ∣ 16 := dvd_trans h3 (dvd_trans (dvd_mul_right _ _) hdvd)
      omega
    · right; right; left; refine ⟨rfl, ?_⟩
      by_contra hgt
      have h5 : 5 ^ 1 ∣ 5 ^ (m.factorization 5 - 1) := Nat.pow_dvd_pow 5 (by omega)
      have : 5 ∣ 16 := dvd_trans h5 (dvd_trans (dvd_mul_right _ _) hdvd)
      omega
    · right; right; right; refine ⟨rfl, ?_⟩
      by_contra hgt
      have h17 : 17 ^ 1 ∣ 17 ^ (m.factorization 17 - 1) := Nat.pow_dvd_pow 17 (by omega)
      have : 17 ∣ 16 := dvd_trans h17 (dvd_trans (dvd_mul_right _ _) hdvd)
      omega
  have ha : m.factorization 2 ≤ 5 := by
    by_cases h2 : 2 ∣ m
    · rcases hfac_bound 2 Nat.prime_two h2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · simp [Nat.factorization_eq_zero_of_not_dvd h2]
  have hb : m.factorization 3 ≤ 1 := by
    by_cases h3 : 3 ∣ m
    · rcases hfac_bound 3 Nat.prime_three h3 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · simp [Nat.factorization_eq_zero_of_not_dvd h3]
  have hc : m.factorization 5 ≤ 1 := by
    by_cases h5 : 5 ∣ m
    · rcases hfac_bound 5 (by decide) h5 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    · simp [Nat.factorization_eq_zero_of_not_dvd h5]
  have hd : m.factorization 17 ≤ 1 := by
    by_cases h17 : 17 ∣ m
    · rcases hfac_bound 17 (by decide) h17 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    · simp [Nat.factorization_eq_zero_of_not_dvd h17]
  -- m = 2^a * 3^b * 5^c * 17^d
  have hsub : m.primeFactors ⊆ {2, 3, 5, 17} := by
    intro p hp
    rcases hfac_bound p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hm_eq : m = 2 ^ (m.factorization 2) * 3 ^ (m.factorization 3) *
      5 ^ (m.factorization 5) * 17 ^ (m.factorization 17) := by
    have hprod := prod_primeFactors_pow (n := m) (Nat.ne_of_gt hm)
    have hfin : ∏ p ∈ ({2, 3, 5, 17} : Finset ℕ), p ^ m.factorization p =
        ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      symm
      apply Finset.prod_subset hsub
      intro p _ hnot
      have : m.factorization p = 0 := by
        rw [Nat.mem_primeFactors] at hnot
        by_cases hp : p.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd (fun hdvd => hnot ⟨hp, hdvd, by omega⟩)
        · exact Nat.factorization_eq_zero_of_not_prime m hp
      rw [this, pow_zero]
    conv_lhs => rw [← hprod, ← hfin]
    have h4 : ∏ p ∈ ({2, 3, 5, 17} : Finset ℕ), p ^ m.factorization p =
        2 ^ m.factorization 2 * (3 ^ m.factorization 3 * (5 ^ m.factorization 5 * 17 ^ m.factorization 17)) := by
      simp [Finset.prod_insert]
    rw [h4]; ring
  set a := m.factorization 2
  set b := m.factorization 3
  set c := m.factorization 5
  set d := m.factorization 17
  have htot_split : (2 ^ a * 3 ^ b * 5 ^ c * 17 ^ d).totient =
      (2 ^ a).totient * (3 ^ b).totient * (5 ^ c).totient * (17 ^ d).totient := by
    have c1 : Nat.Coprime (2 ^ a) (3 ^ b) := (by decide : Nat.Coprime 2 3).pow a b
    have c2 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
      ((by decide : Nat.Coprime 2 5).pow a c).mul_left ((by decide : Nat.Coprime 3 5).pow b c)
    have c3 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c) (17 ^ d) :=
      (((by decide : Nat.Coprime 2 17).pow a d).mul_left ((by decide : Nat.Coprime 3 17).pow b d)).mul_left
        ((by decide : Nat.Coprime 5 17).pow c d)
    rw [Nat.totient_mul c3, Nat.totient_mul c2, Nat.totient_mul c1]
  have hcheck : ∀ (a : Fin 6) (b c d : Fin 2),
      (2 ^ a.val).totient * (3 ^ b.val).totient * (5 ^ c.val).totient * (17 ^ d.val).totient = 16 →
      2 ^ a.val * 3 ^ b.val * 5 ^ c.val * 17 ^ d.val ∈ ([17, 32, 34, 40, 48, 60] : List ℕ) := by
    decide
  have hmem := hcheck ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩
    (by rw [← htot_split, ← hm_eq]; exact htot)
  rw [← hm_eq] at hmem
  simpa using hmem

lemma five_sq_units_ne_four {m : ℕ} [NeZero m]
    (u1 u2 u3 u4 u5 : (ZMod m)ˣ)
    (h1 : u1 ^ 2 = 1) (h2 : u2 ^ 2 = 1) (h3 : u3 ^ 2 = 1) (h4 : u4 ^ 2 = 1) (h5 : u5 ^ 2 = 1)
    (hd : ([u1, u2, u3, u4, u5] : List (ZMod m)ˣ).Nodup) :
    Nat.card {x : (ZMod m)ˣ // x ^ 2 = 1} ≠ 4 := by
  classical
  let l : List {x : (ZMod m)ˣ // x ^ 2 = 1} := [⟨u1, h1⟩, ⟨u2, h2⟩, ⟨u3, h3⟩, ⟨u4, h4⟩, ⟨u5, h5⟩]
  have hs_nodup : l.Nodup := List.Nodup.of_map Subtype.val (by simpa [l] using hd)
  have hs_card : l.toFinset.card = 5 := by rw [List.toFinset_card_of_nodup hs_nodup]; rfl
  have hle : 5 ≤ Fintype.card {x : (ZMod m)ˣ // x ^ 2 = 1} := by
    rw [← hs_card]; exact Finset.card_le_univ l.toFinset
  rw [Nat.card_eq_fintype_card]; omega

theorem numSol_four : numSol 4 = 1 := by
  unfold numSol
  have hset : {m : ℕ | 0 < m ∧ Nonempty ((ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * 4)))} = {32} := by
    ext m
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hm, ⟨e⟩⟩
      have htot : m.totient = 16 := by
        have h1 := Nat.card_congr e.toEquiv
        rw [nat_card_units_eq_totient hm] at h1
        have h2 : Nat.card (Multiplicative (ZMod 2 × ZMod (2 * 4))) = 16 := by
          rw [Nat.card_eq_fintype_card]
          have hcm : Fintype.card (Multiplicative (ZMod 2 × ZMod (2 * 4))) = Fintype.card (ZMod 2 × ZMod (2 * 4)) :=
            Fintype.card_congr Multiplicative.toAdd
          rw [hcm, Fintype.card_prod, ZMod.card, ZMod.card]
        omega
      have hcard4 : Nat.card {x : (ZMod m)ˣ // x ^ 2 = 1} = 4 := by
        rw [nat_card_sq_eq_one_congr e, Nat.card_eq_fintype_card]; decide
      rcases totient_eq_16_mem hm htot with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; rw [Nat.card_eq_fintype_card] at hcard4; exact absurd hcard4 (by decide)
      · rfl
      · exfalso; rw [Nat.card_eq_fintype_card] at hcard4; exact absurd hcard4 (by decide)
      · exfalso
        exact five_sq_units_ne_four (m := 40)
          (Units.mkOfMulEqOne 1 1 (by decide)) (Units.mkOfMulEqOne 9 9 (by decide))
          (Units.mkOfMulEqOne 11 11 (by decide)) (Units.mkOfMulEqOne 19 19 (by decide))
          (Units.mkOfMulEqOne 21 21 (by decide))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hcard4
      · exfalso
        exact five_sq_units_ne_four (m := 48)
          (Units.mkOfMulEqOne 1 1 (by decide)) (Units.mkOfMulEqOne 7 7 (by decide))
          (Units.mkOfMulEqOne 17 17 (by decide)) (Units.mkOfMulEqOne 23 23 (by decide))
          (Units.mkOfMulEqOne 25 25 (by decide))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hcard4
      · exfalso
        exact five_sq_units_ne_four (m := 60)
          (Units.mkOfMulEqOne 1 1 (by decide)) (Units.mkOfMulEqOne 11 11 (by decide))
          (Units.mkOfMulEqOne 19 19 (by decide)) (Units.mkOfMulEqOne 29 29 (by decide))
          (Units.mkOfMulEqOne 31 31 (by decide))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hcard4
    · rintro rfl
      exact ⟨by decide, mulEquiv_zmod_32⟩
  rw [hset, Set.ncard_singleton]

/-! ### Elementary group isomorphisms for odd squarefree `k > 3` -/

def units_zmod_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    (ZMod (a * b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

def units_zmod_two_mul {u : ℕ} (hu : Odd u) :
    (ZMod (2 * u))ˣ ≃* (ZMod u)ˣ := by
  have hcop : Nat.Coprime 2 u := by
    rw [Nat.coprime_two_left]; exact hu
  have e1 := units_zmod_mul_coprime hcop
  have e2 : (ZMod 2)ˣ × (ZMod u)ˣ ≃* (ZMod u)ˣ :=
    { toFun := Prod.snd
      invFun := fun x => (1, x)
      left_inv := fun ⟨a, b⟩ => by
        have ha : a = 1 := by revert a; decide
        ext
        · exact congrArg Units.val ha.symm
        · rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact e1.trans e2

lemma mulEquiv_zmod_of_isCyclic {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    {n : ℕ} (hn : Fintype.card G = n) (hn0 : 0 < n) :
    Nonempty (G ≃* Multiplicative (ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hn]
  let f : Multiplicative (ZMod n) → G := fun x => g ^ x.toAdd.val
  have hf_mul : ∀ x y : Multiplicative (ZMod n), f (x * y) = f x * f y := by
    intro x y
    dsimp only [f]
    rw [← pow_add]
    have hval : (x * y).toAdd.val = (x.toAdd.val + y.toAdd.val) % n := by
      change (x.toAdd + y.toAdd).val = (x.toAdd.val + y.toAdd.val) % n
      exact ZMod.val_add x.toAdd y.toAdd
    have hmod : (x.toAdd.val + y.toAdd.val) % n = (x.toAdd.val + y.toAdd.val) % orderOf g := by
      rw [hord]
    rw [hval, hmod, pow_mod_orderOf]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    dsimp only [f] at hxy
    have hmod : x.toAdd.val ≡ y.toAdd.val [MOD orderOf g] :=
      pow_eq_pow_iff_modEq.mp hxy
    rw [hord] at hmod
    have heq : x.toAdd.val = y.toAdd.val := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt x.toAdd.val_lt, Nat.mod_eq_of_lt y.toAdd.val_lt] at hmod
      exact hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective n heq)
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf_inj, ?_⟩
    rw [hn]
    have hcard_mul : Fintype.card (Multiplicative (ZMod n)) = Fintype.card (ZMod n) :=
      Fintype.card_congr Multiplicative.toAdd
    rw [hcard_mul, ZMod.card n]
  exact ⟨(MulEquiv.ofBijective (MonoidHom.mk' f hf_mul) hf_bij).symm⟩

lemma isCyclic_units_zmod_prime {p : ℕ} (hp : p.Prime) :
    Nonempty ((ZMod p)ˣ ≃* Multiplicative (ZMod (p - 1))) := by
  have : Fact p.Prime := ⟨hp⟩
  exact mulEquiv_zmod_of_isCyclic (ZMod.card_units p) (by have := hp.two_le; omega)

/-- `(ZMod (p ^ 2))ˣ` is cyclic for every prime `p`. -/
lemma isCyclic_units_zmod_sq {p : ℕ} (hp : p.Prime) :
    IsCyclic (ZMod (p ^ 2))ˣ := by
  have hp2 : 0 < p ^ 2 := by have := hp.pos; positivity
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨by omega⟩
  have hcard : Fintype.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
    simp
  have hv_inv : (1 + (p : ZMod (p ^ 2))) * (1 - (p : ZMod (p ^ 2))) = 1 := by
    have hp2z : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
      rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
    linear_combination -hp2z
  let v : (ZMod (p ^ 2))ˣ := Units.mkOfMulEqOne _ _ hv_inv
  have hv_pow : ∀ m : ℕ, ((v ^ m : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = 1 + (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmul : v ^ (m + 1) = v ^ m * v := pow_succ v m
      rw [hmul, Units.val_mul, ih]
      change (1 + (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (1 + (p : ZMod (p ^ 2))) = _
      have hp2z : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
        rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
      push_cast
      linear_combination (m : ZMod (p ^ 2)) * hp2z
  have hv_order : orderOf v = p := by
    have hvp : v ^ p = 1 := by
      ext
      rw [hv_pow, Units.val_one]
      have : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
        rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
      rw [this, add_zero]
    have hv1 : v ≠ 1 := by
      intro h
      have h1 : ((v : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = 1 := congrArg Units.val h
      change 1 + (p : ZMod (p ^ 2)) = 1 at h1
      have hp0 : (p : ZMod (p ^ 2)) = 0 := by linear_combination h1
      rw [ZMod.natCast_eq_zero_iff] at hp0
      have hle := Nat.le_of_dvd hp.pos hp0
      have := hp.two_le
      nlinarith
    have hdvd := orderOf_dvd_of_pow_eq_one hvp
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hself
    · exfalso; exact hv1 (orderOf_eq_one_iff.mp h1)
    · exact hself
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg_ord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  set a : ℕ := g.val.val
  have ha_cop_p : Nat.Coprime a p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have h0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hd
    have hg0 : (g : ZMod p) = 0 := by
      simpa [a, ZMod.natCast_zmod_val] using h0
    exact Units.ne_zero g hg0
  have ha_cop : Nat.Coprime a (p ^ 2) := ha_cop_p.pow_right 2
  let u₀ : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime a ha_cop
  let u : (ZMod (p ^ 2))ˣ := u₀ ^ p
  have hproj : Units.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).toMonoidHom u₀ = g := by
    ext
    change (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) (a : ZMod (p ^ 2)) = (g : ZMod p)
    rw [map_natCast]
    exact ZMod.natCast_zmod_val (g : ZMod p)
  have hu_pow : u ^ (p - 1) = 1 := by
    dsimp only [u]
    rw [← pow_mul]
    have : u₀ ^ (Fintype.card (ZMod (p ^ 2))ˣ) = 1 := pow_card_eq_one
    rwa [hcard] at this
  have hu_ord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hp1_dvd_ord : p - 1 ∣ orderOf u := by
    set φ := Units.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).toMonoidHom
    have hφu : φ u = g := by
      dsimp only [u]
      rw [map_pow, hproj]
      have : g ^ (p - 1) = 1 := by rw [← hg_ord]; exact pow_orderOf_eq_one g
      have hp_eq : p = (p - 1) + 1 := by have := hp.two_le; omega
      have hgp : g ^ p = g ^ ((p - 1) + 1) := by rw [← hp_eq]
      rw [hgp, pow_succ, this, one_mul]
    rw [← hg_ord, ← hφu]
    exact orderOf_map_dvd φ u
  have hu_order : orderOf u = p - 1 := Nat.dvd_antisymm hu_ord_dvd hp1_dvd_ord
  have hcop_uv : Nat.Coprime (orderOf u) (orderOf v) := by
    rw [hu_order, hv_order]
    have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
    rw [Nat.coprime_comm]
    conv_lhs => rw [hp1]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have huv_ord : orderOf (u * v) = Nat.card (ZMod (p ^ 2))ˣ := by
    rw [(Commute.all u v).orderOf_mul_eq_mul_orderOf_of_coprime hcop_uv, hu_order, hv_order,
      Nat.card_eq_fintype_card, hcard, mul_comm]
  exact isCyclic_of_orderOf_eq_card (u * v) huv_ord

lemma mulEquiv_zmod_prime_sq {p : ℕ} (hp : p.Prime) :
    Nonempty ((ZMod (p ^ 2))ˣ ≃* Multiplicative (ZMod (p * (p - 1)))) := by
  have : IsCyclic (ZMod (p ^ 2))ˣ := isCyclic_units_zmod_sq hp
  have : NeZero (p ^ 2) := ⟨by have := hp.pos; positivity⟩
  have hcard : Fintype.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
    simp
  exact mulEquiv_zmod_of_isCyclic hcard (Nat.mul_pos hp.pos (by have := hp.two_le; omega))

lemma mulEquiv_C2_C2k_of_prod {d e : ℕ} (hd : Odd d) (he : Odd e) (hcop : Nat.Coprime d e) :
    Nonempty (Multiplicative (ZMod (2 * d)) × Multiplicative (ZMod (2 * e)) ≃*
      Multiplicative (ZMod 2 × ZMod (2 * (d * e)))) := by
  have h2d : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hd
  have h2e : Nat.Coprime 2 e := Nat.coprime_two_left.mpr he
  have h2de : Nat.Coprime 2 (d * e) := Nat.coprime_two_left.mpr (hd.mul he)
  let e1 : ZMod (2 * d) ≃+ ZMod 2 × ZMod d := (ZMod.chineseRemainder h2d).toAddEquiv
  let e2 : ZMod (2 * e) ≃+ ZMod 2 × ZMod e := (ZMod.chineseRemainder h2e).toAddEquiv
  let e3 : ZMod (d * e) ≃+ ZMod d × ZMod e := (ZMod.chineseRemainder hcop).toAddEquiv
  let e4 : ZMod (2 * (d * e)) ≃+ ZMod 2 × ZMod (d * e) := (ZMod.chineseRemainder h2de).toAddEquiv
  let eqAdd : (ZMod (2 * d) × ZMod (2 * e)) ≃+ (ZMod 2 × ZMod (2 * (d * e))) :=
    { toFun := fun p =>
        let a := e1 p.1
        let b := e2 p.2
        (a.1, e4.symm (b.1, e3.symm (a.2, b.2)))
      invFun := fun q =>
        let c := e4 q.2
        let de := e3 c.2
        (e1.symm (q.1, de.1), e2.symm (c.1, de.2))
      left_inv := fun ⟨x, y⟩ => by simp
      right_inv := fun ⟨x, y⟩ => by simp
      map_add' := fun ⟨x1, y1⟩ ⟨x2, y2⟩ => by
        ext
        · simp [map_add]
        · simp only [Prod.fst_add, Prod.snd_add, map_add]
          rw [← map_add e4.symm, Prod.mk_add_mk, ← map_add e3.symm, Prod.mk_add_mk] }
  let eProd : Multiplicative (ZMod (2 * d)) × Multiplicative (ZMod (2 * e)) ≃*
      Multiplicative (ZMod (2 * d) × ZMod (2 * e)) :=
    { toFun := fun p => Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
      invFun := fun x => (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨eProd.trans eqAdd.toMultiplicative⟩

/-! ### Slot classification and exact `numSol` formula for odd squarefree `k > 3` -/

def Slot (d s : ℕ) : Prop :=
  (s = 2 * d + 1 ∧ s.Prime) ∨ (∃ p, p.Prime ∧ Odd p ∧ p * (p - 1) = 2 * d ∧ s = p ^ 2)

open Classical in
noncomputable def slotCount (d : ℕ) : ℕ :=
  (if (2 * d + 1).Prime then 1 else 0) +
  (if ∃ p, p.Prime ∧ Odd p ∧ p * (p - 1) = 2 * d then 1 else 0)

lemma Slot_totient {d s : ℕ} (h : Slot d s) : s.totient = 2 * d ∧ Odd s ∧ 1 < s := by
  rcases h with ⟨rfl, hp⟩ | ⟨p, hp, hodd, hmul, rfl⟩
  · refine ⟨by rw [Nat.totient_prime hp]; omega, ⟨d, by omega⟩, hp.one_lt⟩
  · refine ⟨?_, hodd.pow, by have := hp.two_le; nlinarith⟩
    rw [Nat.totient_prime_pow hp (by omega)]
    simpa using hmul

lemma Slot_units_equiv {d s : ℕ} (h : Slot d s) :
    Nonempty ((ZMod s)ˣ ≃* Multiplicative (ZMod (2 * d))) := by
  rcases h with ⟨rfl, hp⟩ | ⟨p, hp, _, hmul, rfl⟩
  · simpa using isCyclic_units_zmod_prime hp
  · rw [← hmul]; exact mulEquiv_zmod_prime_sq hp

lemma Slot_isPrimePow {d s : ℕ} (h : Slot d s) : ∃ p e, p.Prime ∧ Odd p ∧ 0 < e ∧ s = p ^ e := by
  rcases h with ⟨rfl, hp⟩ | ⟨p, hp, hodd, _, rfl⟩
  · exact ⟨2 * d + 1, 1, hp, ⟨d, by omega⟩, by omega, by simp⟩
  · exact ⟨p, 2, hp, hodd, by omega, rfl⟩

lemma prime_mul_pred_inj {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (h : p * (p - 1) = q * (q - 1)) : p = q := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt2 : p - 1 < q - 1 := by omega
    have : p * (p - 1) < q * (q - 1) := Nat.mul_lt_mul_of_lt_of_lt hlt hlt2
    omega
  · have hgt2 : q - 1 < p - 1 := by omega
    have : q * (q - 1) < p * (p - 1) := Nat.mul_lt_mul_of_lt_of_lt hgt hgt2
    omega

lemma ncard_Slot (d : ℕ) : {s : ℕ | Slot d s}.ncard = slotCount d := by
  classical
  set A : Set ℕ := {s | s = 2 * d + 1 ∧ s.Prime}
  set B : Set ℕ := {s | ∃ p, p.Prime ∧ Odd p ∧ p * (p - 1) = 2 * d ∧ s = p ^ 2}
  have hunion : {s : ℕ | Slot d s} = A ∪ B := rfl
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro s ⟨_, hs_p⟩ ⟨p, hp, _, _, rfl⟩
    have hdvd : p ∣ p ^ 2 := dvd_pow_self p (by decide)
    have h2 := hp.two_le
    rcases hs_p.eq_one_or_self_of_dvd p hdvd with h1 | hself <;> nlinarith
  have hA : A.ncard = if (2 * d + 1).Prime then 1 else 0 := by
    by_cases hp : (2 * d + 1).Prime
    · have : A = {2 * d + 1} := by
        ext s; simp only [A, Set.mem_setOf_eq, Set.mem_singleton_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hp⟩⟩
      rw [this, Set.ncard_singleton, if_pos hp]
    · have : A = ∅ := by
        ext s; simp only [A, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl, h⟩; exact hp h
      rw [this, Set.ncard_empty, if_neg hp]
  have hB : B.ncard = if ∃ p, p.Prime ∧ Odd p ∧ p * (p - 1) = 2 * d then 1 else 0 := by
    by_cases hex : ∃ p, p.Prime ∧ Odd p ∧ p * (p - 1) = 2 * d
    · obtain ⟨p, hp, hodd, hmul⟩ := hex
      have hBeq : B = {p ^ 2} := by
        ext s
        simp only [B, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨q, hq, _, hqmul, rfl⟩
          have : q = p := prime_mul_pred_inj hq.one_le hp.one_le (hqmul.trans hmul.symm)
          rw [this]
        · rintro rfl; exact ⟨p, hp, hodd, hmul, rfl⟩
      rw [hBeq, Set.ncard_singleton, if_pos ⟨p, hp, hodd, hmul⟩]
    · have : B = ∅ := by
        ext s; simp only [B, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨p, hp, hodd, hmul, _⟩
        exact hex ⟨p, hp, hodd, hmul⟩
      rw [this, Set.ncard_empty, if_neg hex]
  have hAfin : A.Finite := (Set.finite_singleton (2 * d + 1)).subset (fun _ h => h.1)
  have hBfin : B.Finite := by
    by_cases hex : ∃ p, p.Prime ∧ Odd p ∧ p * (p - 1) = 2 * d
    · obtain ⟨p, hp, hodd, hmul⟩ := hex
      exact (Set.finite_singleton (p ^ 2)).subset (by
        rintro s ⟨q, hq, _, hqmul, rfl⟩
        have : q = p := prime_mul_pred_inj hq.one_le hp.one_le (hqmul.trans hmul.symm)
        simp [this])
    · have : B = ∅ := by
        ext s; simp only [B, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨p, hp, hodd, hmul, _⟩; exact hex ⟨p, hp, hodd, hmul⟩
      rw [this]; exact Set.finite_empty
  rw [hunion, Set.ncard_union_eq hdisj hAfin hBfin, hA, hB]
  unfold slotCount
  congr 1

/-- If `d` is odd squarefree and `(p ^ e).totient = 2 * d` for an odd prime `p` and `e ≥ 1`, then `Slot d (p ^ e)`. -/
lemma slot_of_totient_prime_pow {d p e : ℕ} (hd_odd : Odd d) (hd_sqf : Squarefree d)
    (hp : p.Prime) (hp_odd : Odd p) (he : 0 < e) (htot : (p ^ e).totient = 2 * d) :
    Slot d (p ^ e) := by
  rw [Nat.totient_prime_pow hp he] at htot
  rcases Nat.eq_or_lt_of_le he with rfl | he2
  · left
    simp only [Nat.sub_self, pow_zero, one_mul, pow_one] at htot ⊢
    exact ⟨by have := hp.two_le; omega, hp⟩
  · right
    have hp_cop2 : Nat.Coprime (p ^ (e - 1)) 2 :=
      (Nat.coprime_two_right.mpr hp_odd).pow_left _
    have hpow_dvd : p ^ (e - 1) ∣ d :=
      hp_cop2.dvd_of_dvd_mul_left ⟨p - 1, htot.symm⟩
    have he_eq : e = 2 := by
      by_contra hne
      have hge : 2 ≤ e - 1 := by omega
      have hp2 : p * p ∣ d := dvd_trans (by rw [← sq]; exact Nat.pow_dvd_pow p hge) hpow_dvd
      exact hp.ne_one (Nat.isUnit_iff.mp (hd_sqf p hp2))
    subst he_eq
    refine ⟨p, hp, hp_odd, ?_, rfl⟩
    simpa using htot

/-- Zero prime collisions for ANY odd squarefree `k > 3`! -/
lemma Slot_coprime_of_mul_sqf {k d e s t : ℕ} (hk_odd : Odd k) (hk_sqf : Squarefree k) (hk3 : 3 < k)
    (hde : d * e = k) (hs : Slot d s) (ht : Slot e t) : Nat.Coprime s t := by
  have hd_ne : d ≠ e := by
    rintro rfl
    have : d * d ∣ k := ⟨1, by omega⟩
    have hd1 : d = 1 := Nat.isUnit_iff.mp (hk_sqf d this)
    subst hd1; omega
  rcases hs with ⟨rfl, hps⟩ | ⟨p, hp, hp_odd, hpmul, rfl⟩
  · rcases ht with ⟨rfl, hpt⟩ | ⟨q, hq, hq_odd, hqmul, rfl⟩
    · rw [Nat.coprime_primes hps hpt]; omega
    · rw [Nat.coprime_pow_right_iff (by omega), Nat.coprime_primes hps hq]
      intro hEq
      have hq1 : q - 1 = 2 * d := by omega
      have he_eq : q * d = e := by rw [hq1] at hqmul; linarith
      have hd2 : d * d ∣ k := ⟨q, by rw [← hde, ← he_eq]; ring⟩
      have hd1 : d = 1 := Nat.isUnit_iff.mp (hk_sqf d hd2)
      subst hd1
      have hq3 : q = 3 := by omega
      subst hq3
      linarith
  · rcases ht with ⟨rfl, hpt⟩ | ⟨q, hq, hq_odd, hqmul, rfl⟩
    · rw [Nat.coprime_pow_left_iff (by omega), Nat.coprime_primes hp hpt]
      intro hEq
      have hp1 : p - 1 = 2 * e := by omega
      have hd_eq : p * e = d := by rw [hp1] at hpmul; linarith
      have he2 : e * e ∣ k := ⟨p, by rw [← hde, ← hd_eq]; ring⟩
      have he1 : e = 1 := Nat.isUnit_iff.mp (hk_sqf e he2)
      subst he1
      have hp3 : p = 3 := by omega
      subst hp3
      linarith
    · rw [Nat.coprime_pow_left_iff (by omega), Nat.coprime_pow_right_iff (by omega),
        Nat.coprime_primes hp hq]
      rintro rfl
      have hpd : p ∣ d := (Nat.coprime_two_right.mpr hp_odd).dvd_of_dvd_mul_left ⟨p - 1, hpmul.symm⟩
      have hpe : p ∣ e := (Nat.coprime_two_right.mpr hp_odd).dvd_of_dvd_mul_left ⟨p - 1, hqmul.symm⟩
      have hp2 : p * p ∣ k := by rw [← hde]; exact mul_dvd_mul hpd hpe
      exact hp.ne_one (Nat.isUnit_iff.mp (hk_sqf p hp2))

def splitList : List ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | [], d, e => [(d, e)]
  | q :: qs, d, e => splitList qs d (e * q) ++ splitList qs (d * q) e

lemma prod_eq_of_mem_splitList :
    ∀ qs d e a b, (a, b) ∈ splitList qs d e → a * b = d * e * qs.prod
  | [], d, e, a, b, h => by
    simp only [splitList, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | q :: qs, d, e, a, b, h => by
    simp only [splitList, List.mem_append] at h
    rcases h with h | h
    · have := prod_eq_of_mem_splitList qs d (e * q) a b h
      rw [List.prod_cons]; linarith
    · have := prod_eq_of_mem_splitList qs (d * q) e a b h
      rw [List.prod_cons]; linarith

lemma dvd_of_mem_splitList :
    ∀ qs d e a b, (a, b) ∈ splitList qs d e → d ∣ a ∧ e ∣ b ∧ a ∣ d * qs.prod
  | [], d, e, a, b, h => by
    simp only [splitList, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | q :: qs, d, e, a, b, h => by
    simp only [splitList, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h1, h2, h3⟩ := dvd_of_mem_splitList qs d (e * q) a b h
      refine ⟨h1, dvd_trans (dvd_mul_right e q) h2, ?_⟩
      rw [List.prod_cons]
      exact dvd_trans h3 ⟨q, by ring⟩
    · obtain ⟨h1, h2, h3⟩ := dvd_of_mem_splitList qs (d * q) e a b h
      refine ⟨dvd_trans (dvd_mul_right d q) h1, h2, ?_⟩
      rw [List.prod_cons]
      simpa [mul_assoc, mul_left_comm, mul_comm] using h3

lemma mem_splitList_of_dvd :
    ∀ qs d e a b, 0 < d → 0 < e → qs.Pairwise (· < ·) → (∀ q ∈ qs, q.Prime) →
      (∀ q ∈ qs, ¬ q ∣ d) → (∀ q ∈ qs, ¬ q ∣ e) →
      a * b = d * e * qs.prod → d ∣ a → e ∣ b →
      (a, b) ∈ splitList qs d e
  | [], d, e, a, b, hd0, he0, _, _, _, _, hprod, hda, heb => by
    simp only [List.prod_nil, mul_one] at hprod
    simp only [splitList, List.mem_singleton, Prod.mk.injEq]
    obtain ⟨u, rfl⟩ := hda
    obtain ⟨v, rfl⟩ := heb
    have hde : 0 < d * e := Nat.mul_pos hd0 he0
    have huv : u * v = 1 := by
      have : d * e * (u * v) = d * e * 1 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hde this
    obtain ⟨rfl, rfl⟩ := mul_eq_one.mp huv
    simp
  | q :: qs, d, e, a, b, hd0, he0, hpw, hpr, hnd, hne, hprod, hda, heb => by
    rw [List.pairwise_cons] at hpw
    have hqp : q.Prime := hpr q (by simp)
    have hq_dvd_ab : q ∣ a * b := by
      rw [hprod, List.prod_cons]; exact ⟨d * e * qs.prod, by ring⟩
    simp only [splitList, List.mem_append]
    rcases hqp.dvd_mul.mp hq_dvd_ab with hqa | hqb
    · right
      have hcop : Nat.Coprime d q := (hqp.coprime_iff_not_dvd.mpr (hnd q (by simp))).symm
      have hdqa : d * q ∣ a := hcop.mul_dvd_of_dvd_of_dvd hda hqa
      apply mem_splitList_of_dvd qs (d * q) e a b (Nat.mul_pos hd0 hqp.pos) he0 hpw.2
        (fun r hr => hpr r (by simp [hr]))
      · intro r hr hrdq
        rcases (hpr r (by simp [hr])).dvd_mul.mp hrdq with hrd | hrq
        · exact hnd r (by simp [hr]) hrd
        · rcases hqp.eq_one_or_self_of_dvd r hrq with h1 | rfl
          · exact (hpr r (by simp [hr])).ne_one h1
          · exact lt_irrefl _ (hpw.1 r hr)
      · intro r hr; exact hne r (by simp [hr])
      · rw [List.prod_cons] at hprod; linarith
      · exact hdqa
      · exact heb
    · left
      have hcop : Nat.Coprime e q := (hqp.coprime_iff_not_dvd.mpr (hne q (by simp))).symm
      have heqb : e * q ∣ b := hcop.mul_dvd_of_dvd_of_dvd heb hqb
      apply mem_splitList_of_dvd qs d (e * q) a b hd0 (Nat.mul_pos he0 hqp.pos) hpw.2
        (fun r hr => hpr r (by simp [hr]))
      · intro r hr; exact hnd r (by simp [hr])
      · intro r hr hreq
        rcases (hpr r (by simp [hr])).dvd_mul.mp hreq with hre | hrq
        · exact hne r (by simp [hr]) hre
        · rcases hqp.eq_one_or_self_of_dvd r hrq with h1 | rfl
          · exact (hpr r (by simp [hr])).ne_one h1
          · exact lt_irrefl _ (hpw.1 r hr)
      · rw [List.prod_cons] at hprod; linarith
      · exact hda
      · exact heqb

lemma nodup_splitList :
    ∀ qs d e, qs.Pairwise (· < ·) → (∀ q ∈ qs, q.Prime) →
      (∀ q ∈ qs, ¬ q ∣ d) → (splitList qs d e).Nodup
  | [], _, _, _, _, _ => List.nodup_singleton _
  | q :: qs, d, e, hpw, hpr, hnd => by
    rw [List.pairwise_cons] at hpw
    have hqp : q.Prime := hpr q (by simp)
    simp only [splitList, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_splitList qs d (e * q) hpw.2 (fun r hr => hpr r (by simp [hr]))
        (fun r hr => hnd r (by simp [hr]))
    · refine nodup_splitList qs (d * q) e hpw.2 (fun r hr => hpr r (by simp [hr])) ?_
      intro r hr hrdq
      rcases (hpr r (by simp [hr])).dvd_mul.mp hrdq with hrd | hrq
      · exact hnd r (by simp [hr]) hrd
      · rcases hqp.eq_one_or_self_of_dvd r hrq with h1 | rfl
        · exact (hpr r (by simp [hr])).ne_one h1
        · exact lt_irrefl _ (hpw.1 r hr)
    · intro x hx y hy hxy
      subst hxy
      rcases x with ⟨a, b⟩
      have h1 := (dvd_of_mem_splitList qs d (e * q) a b hx).2.2
      have h2 := (dvd_of_mem_splitList qs (d * q) e a b hy).1
      have hqa : q ∣ a := dvd_trans (dvd_mul_left q d) h2
      have hqdqs : q ∣ d * qs.prod := dvd_trans hqa h1
      rcases hqp.dvd_mul.mp hqdqs with hqd | hqqs
      · exact hnd q (by simp) hqd
      · obtain ⟨r, hr, hqr⟩ := prime_dvd_list_prod hqp qs hqqs
        rcases (hpr r (by simp [hr])).eq_one_or_self_of_dvd q hqr with h1 | hEq
        · exact hqp.ne_one h1
        · exact lt_irrefl _ (hEq ▸ hpw.1 r hr)

lemma squarefree_of_pairwise_primes :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ p ∈ ps, p.Prime) → Squarefree ps.prod
  | [], _, _ => by simp
  | p :: ps, hpw, hpr => by
    rw [List.pairwise_cons] at hpw
    have hpp : p.Prime := hpr p (by simp)
    have ih := squarefree_of_pairwise_primes ps hpw.2 (fun q hq => hpr q (by simp [hq]))
    rw [List.prod_cons, Nat.squarefree_mul_iff]
    refine ⟨?_, hpp.squarefree, ih⟩
    rw [hpp.coprime_iff_not_dvd]
    intro hd
    obtain ⟨q, hq, hpq⟩ := prime_dvd_list_prod hpp ps hd
    rcases (hpr q (by simp [hq])).eq_one_or_self_of_dvd p hpq with h1 | hEq
    · exact hpp.ne_one h1
    · exact lt_irrefl _ (hEq ▸ hpw.1 q hq)

lemma odd_prod_of_odd : ∀ ps : List ℕ, (∀ p ∈ ps, Odd p) → Odd ps.prod
  | [], _ => by simp
  | p :: ps, h => by
    rw [List.prod_cons]
    exact (h p (by simp)).mul (odd_prod_of_odd ps (fun q hq => h q (by simp [hq])))

lemma totient_finset_prod_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i j => Nat.Coprime (f i) (f j)) :
    (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i).totient := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
      apply Nat.Coprime.prod_right
      intro i hi
      exact hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [Nat.totient_mul hcop_a, ih]
    exact hcop.mono (Finset.subset_insert a s)

lemma mem_sol_iff_of_odd_sqf {p0 : ℕ} {tail : List ℕ}
    (hpw : (p0 :: tail).Pairwise (· < ·))
    (hpr : ∀ p ∈ p0 :: tail, p.Prime ∧ Odd p)
    (hk3 : 3 < (p0 :: tail).prod) :
    let k := (p0 :: tail).prod
    ∀ m : ℕ, (0 < m ∧ Nonempty ((ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * k)))) ↔
      (∃ s, Slot k s ∧ m = 4 * s) ∨
      (∃ ab ∈ splitList tail 1 p0, ∃ s t, Slot ab.1 s ∧ Slot ab.2 t ∧ m = s * t) ∨
      (∃ ab ∈ splitList tail 1 p0, ∃ s t, Slot ab.1 s ∧ Slot ab.2 t ∧ m = 2 * (s * t)) := by
  intro k m
  have hk_sqf : Squarefree k := squarefree_of_pairwise_primes (p0 :: tail) hpw (fun p hp => (hpr p hp).1)
  have hk_odd : Odd k := odd_prod_of_odd (p0 :: tail) (fun p hp => (hpr p hp).2)
  have hp0_p : p0.Prime := (hpr p0 (by simp)).1
  have hp0_odd : Odd p0 := (hpr p0 (by simp)).2
  rw [List.pairwise_cons] at hpw
  constructor
  · rintro ⟨hm, ⟨e⟩⟩
    have : NeZero m := ⟨by omega⟩
    have : NeZero (2 * k) := ⟨by omega⟩
    have htot : m.totient = 4 * k := by
      have h1 := Nat.card_congr e.toEquiv
      rw [nat_card_units_eq_totient hm] at h1
      have h2 : Nat.card (Multiplicative (ZMod 2 × ZMod (2 * k))) = 4 * k := by
        rw [Nat.card_eq_fintype_card]
        have hcm : Fintype.card (Multiplicative (ZMod 2 × ZMod (2 * k))) = Fintype.card (ZMod 2 × ZMod (2 * k)) :=
          Fintype.card_congr Multiplicative.toAdd
        rw [hcm, Fintype.card_prod, ZMod.card, ZMod.card]; ring
      omega
    have hexp : ∀ x : (ZMod m)ˣ, x ^ (2 * k) = 1 := by
      intro x
      apply e.injective
      rw [map_pow, map_one]
      have hadd : (2 * k) • (e x).toAdd = (0 : ZMod 2 × ZMod (2 * k)) := by
        apply Prod.ext
        · change (2 * k) • (e x).toAdd.1 = (0 : ZMod 2)
          rw [nsmul_eq_mul]
          have : ((2 * k : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff (2 * k) 2).mpr ⟨k, rfl⟩
          rw [this, zero_mul]
        · change (2 * k) • (e x).toAdd.2 = (0 : ZMod (2 * k))
          rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      exact Multiplicative.toAdd.injective (by simpa using hadd)
    have hnot_cyc : ¬ IsCyclic (ZMod m)ˣ := by
      intro hcyc
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      have hord : orderOf g = 4 * k := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, nat_card_units_eq_totient hm, htot]
      have hdvd : orderOf g ∣ 2 * k := orderOf_dvd_of_pow_eq_one (hexp g)
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    set a := m.factorization 2
    set u := m / 2 ^ a
    have hpow2 : 2 ^ a ∣ m := Nat.ordProj_dvd m 2
    have hm_eq : 2 ^ a * u = m := Nat.mul_div_cancel' hpow2
    have hu_odd : Odd u := by
      rw [← Nat.coprime_two_left]
      exact Nat.coprime_ordCompl Nat.prime_two (Nat.ne_of_gt hm)
    have hu_pos : 0 < u :=
      Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hm_eq; omega)
    have hcop_2u : Nat.Coprime (2 ^ a) u := (Nat.coprime_two_left.mpr hu_odd).pow_left a
    have htot_split : (2 ^ a).totient * u.totient = 4 * k := by
      rw [← Nat.totient_mul hcop_2u, hm_eq, htot]
    have ha_le : a ≤ 2 := by
      by_contra hgt
      rcases Nat.eq_or_lt_of_le (show 3 ≤ a by omega) with ha3 | ha4
      · have htot_u : u.totient = k := by
          have : (2 ^ 3).totient = 4 := by decide
          rw [← ha3, this] at htot_split; omega
        have hu1 : u = 1 := by
          by_contra hne
          set p := u.minFac
          have hp : p.Prime := Nat.minFac_prime hne
          have hpu : p ∣ u := Nat.minFac_dvd u
          have hp_odd : Odd p := Odd.of_dvd_nat hu_odd hpu
          have hdvd := totient_prime_pow_dvd hu_pos hp hpu
          rw [Nat.totient_prime_pow hp (hp.factorization_pos_of_dvd (Nat.ne_of_gt hu_pos) hpu), htot_u] at hdvd
          have h2p1 : 2 ∣ p - 1 := by rcases hp_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
          have h2k : 2 ∣ k := dvd_trans h2p1 (dvd_trans (dvd_mul_left _ _) hdvd)
          rcases hk_odd with ⟨r, hr⟩; omega
        rw [hu1, Nat.totient_one] at htot_u; omega
      · have h8 : 8 ∣ (2 ^ a).totient := by
          rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
          simp only [Nat.reduceSub, mul_one]
          have : 2 ^ 3 ∣ 2 ^ (a - 1) := Nat.pow_dvd_pow 2 (by omega)
          simpa using this
        have h8k : 8 ∣ 4 * k := dvd_trans h8 ⟨u.totient, htot_split.symm⟩
        rcases hk_odd with ⟨r, hr⟩; omega
    have h2pow_dvd : 2 ^ u.primeFactors.card ∣ u.totient := by
      have hu_prod : ∏ p ∈ u.primeFactors, p ^ (u.factorization p) = u :=
        prod_primeFactors_pow (Nat.ne_of_gt hu_pos)
      have htot_prod : u.totient = ∏ p ∈ u.primeFactors, (p ^ (u.factorization p)).totient := by
        conv_lhs => rw [← hu_prod]
        apply totient_finset_prod_coprime
        intro p hp q hq hpq
        have hp' := Nat.prime_of_mem_primeFactors hp
        have hq' := Nat.prime_of_mem_primeFactors hq
        exact (hp'.coprime_iff_not_dvd.mpr (fun hd => hpq (hq'.eq_one_or_self_of_dvd p hd |>.resolve_left hp'.ne_one))).pow _ _
      rw [htot_prod]
      have h2_each : ∀ p ∈ u.primeFactors, 2 ∣ (p ^ (u.factorization p)).totient := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpu := Nat.dvd_of_mem_primeFactors hp
        have hp_odd := Odd.of_dvd_nat hu_odd hpu
        rw [Nat.totient_prime_pow hpp (hpp.factorization_pos_of_dvd (Nat.ne_of_gt hu_pos) hpu)]
        have h2p1 : 2 ∣ p - 1 := by rcases hp_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
        exact dvd_mul_of_dvd_right h2p1 _
      have := Finset.prod_dvd_prod_of_dvd (fun _ => 2) (fun p => (p ^ (u.factorization p)).totient) h2_each
      simpa [Finset.prod_const] using this
    rcases (show a = 2 ∨ a = 0 ∨ a = 1 by omega) with ha2 | ha01
    · have htot_u : u.totient = 2 * k := by
        have : (2 ^ 2).totient = 2 := by decide
        rw [ha2, this] at htot_split; omega
      have hcard_le : u.primeFactors.card ≤ 1 := by
        by_contra hgt
        have : 2 ^ 2 ∣ 2 ^ u.primeFactors.card := Nat.pow_dvd_pow 2 (by omega)
        have h4 : 4 ∣ 2 * k := by rw [← htot_u]; exact dvd_trans this h2pow_dvd
        rcases hk_odd with ⟨r, hr⟩; omega
      have hcard_ne0 : u.primeFactors.card ≠ 0 := by
        intro h0
        have hu1 : u = 1 := by
          have := prod_primeFactors_pow (n := u) (Nat.ne_of_gt hu_pos)
          rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at this
          exact this.symm
        rw [hu1, Nat.totient_one] at htot_u; omega
      have hcard1 : u.primeFactors.card = 1 := by omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
      have hpmem : p ∈ u.primeFactors := by rw [hp_eq]; simp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
      have hpu : p ∣ u := Nat.dvd_of_mem_primeFactors hpmem
      have hp_odd : Odd p := Odd.of_dvd_nat hu_odd hpu
      have hu_eq : u = p ^ (u.factorization p) := by
        have := prod_primeFactors_pow (n := u) (Nat.ne_of_gt hu_pos)
        rw [hp_eq, Finset.prod_singleton] at this
        exact this.symm
      have he_pos : 0 < u.factorization p := hpp.factorization_pos_of_dvd (Nat.ne_of_gt hu_pos) hpu
      have hslot : Slot k u := by
        rw [hu_eq]
        exact slot_of_totient_prime_pow hk_odd hk_sqf hpp hp_odd he_pos (hu_eq ▸ htot_u)
      left
      exact ⟨u, hslot, by rw [← hm_eq, ha2]; norm_num⟩
    · have htot_u : u.totient = 4 * k := by
        rcases ha01 with ha0 | ha1
        · rw [ha0] at htot_split; simpa using htot_split
        · rw [ha1] at htot_split; simpa using htot_split
      have hcard_le : u.primeFactors.card ≤ 2 := by
        by_contra hgt
        have : 2 ^ 3 ∣ 2 ^ u.primeFactors.card := Nat.pow_dvd_pow 2 (by omega)
        have h8 : 8 ∣ 4 * k := by rw [← htot_u]; exact dvd_trans this h2pow_dvd
        rcases hk_odd with ⟨r, hr⟩; omega
      have hcard_ne0 : u.primeFactors.card ≠ 0 := by
        intro h0
        have hu1 : u = 1 := by
          have := prod_primeFactors_pow (n := u) (Nat.ne_of_gt hu_pos)
          rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at this
          exact this.symm
        rw [hu1, Nat.totient_one] at htot_u; omega
      have hcard_ne1 : u.primeFactors.card ≠ 1 := by
        intro h1
        obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
        have hpmem : p ∈ u.primeFactors := by rw [hp_eq]; simp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
        have hpu : p ∣ u := Nat.dvd_of_mem_primeFactors hpmem
        have hp_odd : Odd p := Odd.of_dvd_nat hu_odd hpu
        have hu_eq : u = p ^ (u.factorization p) := by
          have := prod_primeFactors_pow (n := u) (Nat.ne_of_gt hu_pos)
          rw [hp_eq, Finset.prod_singleton] at this
          exact this.symm
        set f := u.factorization p
        have hf_pos : 0 < f := hpp.factorization_pos_of_dvd (Nat.ne_of_gt hu_pos) hpu
        have htot_pf : p ^ (f - 1) * (p - 1) = 4 * k := by
          rw [← Nat.totient_prime_pow hpp hf_pos, ← hu_eq, htot_u]
        have hf_le2 : f ≤ 2 := by
          by_contra hgt
          have hcop4 : Nat.Coprime (p ^ (f - 1)) 4 :=
            ((Nat.coprime_two_right.mpr hp_odd).pow_right 2).pow_left _
          have hpow_dvd : p ^ (f - 1) ∣ k := hcop4.dvd_of_dvd_mul_left ⟨p - 1, htot_pf.symm⟩
          have hp2 : p * p ∣ k := dvd_trans (by rw [← sq]; exact Nat.pow_dvd_pow p (by omega)) hpow_dvd
          exact hpp.ne_one (Nat.isUnit_iff.mp (hk_sqf p hp2))
        have hcyc_u : IsCyclic (ZMod u)ˣ := by
          rw [hu_eq]
          rcases (show f = 1 ∨ f = 2 by omega) with hf1 | hf2
          · rw [hf1, pow_one]; have : Fact p.Prime := ⟨hpp⟩; infer_instance
          · rw [hf2]; exact isCyclic_units_zmod_sq hpp
        have hcyc_m : IsCyclic (ZMod m)ˣ := by
          rcases ha01 with ha0 | ha1
          · have hmu : m = u := by rw [← hm_eq, ha0]; simp
            rwa [hmu]
          · have hm2u : m = 2 * u := by rw [← hm_eq, ha1]; simp
            rw [hm2u]
            exact isCyclic_of_surjective _ (units_zmod_two_mul hu_odd).symm.surjective
        exact hnot_cyc hcyc_m
      have hcard2 : u.primeFactors.card = 2 := by omega
      obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hcard2
      have hpmem : p ∈ u.primeFactors := by rw [hpq_eq]; simp
      have hqmem : q ∈ u.primeFactors := by rw [hpq_eq]; simp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
      have hp_odd : Odd p := Odd.of_dvd_nat hu_odd (Nat.dvd_of_mem_primeFactors hpmem)
      have hq_odd : Odd q := Odd.of_dvd_nat hu_odd (Nat.dvd_of_mem_primeFactors hqmem)
      set s1 := p ^ (u.factorization p)
      set s2 := q ^ (u.factorization q)
      have hu_eq : u = s1 * s2 := by
        have := prod_primeFactors_pow (n := u) (Nat.ne_of_gt hu_pos)
        rw [hpq_eq, Finset.prod_pair hpq] at this
        exact this.symm
      have hcop_s : Nat.Coprime s1 s2 :=
        ((Nat.coprime_primes hpp hqp).mpr hpq).pow _ _
      have htot_s : s1.totient * s2.totient = 4 * k := by
        rw [← Nat.totient_mul hcop_s, ← hu_eq, htot_u]
      have hs1_even : 2 ∣ s1.totient := by
        rw [Nat.totient_prime_pow hpp (hpp.factorization_pos_of_dvd (Nat.ne_of_gt hu_pos) (Nat.dvd_of_mem_primeFactors hpmem))]
        rcases hp_odd with ⟨r, hr⟩; exact dvd_mul_of_dvd_right ⟨r, by omega⟩ _
      have hs2_even : 2 ∣ s2.totient := by
        rw [Nat.totient_prime_pow hqp (hqp.factorization_pos_of_dvd (Nat.ne_of_gt hu_pos) (Nat.dvd_of_mem_primeFactors hqmem))]
        rcases hq_odd with ⟨r, hr⟩; exact dvd_mul_of_dvd_right ⟨r, by omega⟩ _
      obtain ⟨d1, hd1⟩ := hs1_even
      obtain ⟨d2, hd2⟩ := hs2_even
      have hd12 : d1 * d2 = k := by rw [hd1, hd2] at htot_s; linarith
      have hd1_odd : Odd d1 := Odd.of_dvd_nat hk_odd ⟨d2, hd12.symm⟩
      have hd2_odd : Odd d2 := Odd.of_dvd_nat hk_odd ⟨d1, by rw [mul_comm, hd12]⟩
      have hd1_sqf : Squarefree d1 := hk_sqf.squarefree_of_dvd ⟨d2, hd12.symm⟩
      have hd2_sqf : Squarefree d2 := hk_sqf.squarefree_of_dvd ⟨d1, by rw [mul_comm, hd12]⟩
      have hslot1 : Slot d1 s1 :=
        slot_of_totient_prime_pow hd1_odd hd1_sqf hpp hp_odd
          (hpp.factorization_pos_of_dvd (Nat.ne_of_gt hu_pos) (Nat.dvd_of_mem_primeFactors hpmem)) hd1
      have hslot2 : Slot d2 s2 :=
        slot_of_totient_prime_pow hd2_odd hd2_sqf hqp hq_odd
          (hqp.factorization_pos_of_dvd (Nat.ne_of_gt hu_pos) (Nat.dvd_of_mem_primeFactors hqmem)) hd2
      have hp0_k : p0 ∣ d1 * d2 := by rw [hd12]; exact dvd_mul_right p0 tail.prod
      have hnot_tail_p0 : ∀ r ∈ tail, ¬ r ∣ p0 := by
        intro r hr hrp0
        have hrp := (hpr r (by simp [hr])).1
        rcases hp0_p.eq_one_or_self_of_dvd r hrp0 with h1 | hEq
        · exact hrp.ne_one h1
        · subst hEq; exact lt_irrefl _ (hpw.1 r hr)
      have hnot_tail_1 : ∀ r ∈ tail, ¬ r ∣ 1 := fun r hr h1 => (hpr r (by simp [hr])).1.not_dvd_one h1
      have hex_pair : ∃ ab ∈ splitList tail 1 p0, ∃ s t, Slot ab.1 s ∧ Slot ab.2 t ∧ u = s * t := by
        rcases hp0_p.dvd_mul.mp hp0_k with hp01 | hp02
        · refine ⟨(d2, d1), ?_, s2, s1, hslot2, hslot1, by rw [hu_eq, mul_comm]⟩
          apply mem_splitList_of_dvd tail 1 p0 d2 d1 (by omega) hp0_p.pos hpw.2
            (fun r hr => (hpr r (by simp [hr])).1) hnot_tail_1 hnot_tail_p0
          · rw [mul_comm, hd12]; simp [k, List.prod_cons]
          · exact one_dvd _
          · exact hp01
        · refine ⟨(d1, d2), ?_, s1, s2, hslot1, hslot2, hu_eq⟩
          apply mem_splitList_of_dvd tail 1 p0 d1 d2 (by omega) hp0_p.pos hpw.2
            (fun r hr => (hpr r (by simp [hr])).1) hnot_tail_1 hnot_tail_p0
          · rw [hd12]; simp [k, List.prod_cons]
          · exact one_dvd _
          · exact hp02
      obtain ⟨ab, hab, s, t, hs, ht, hst⟩ := hex_pair
      rcases ha01 with ha0 | ha1
      · right; left; exact ⟨ab, hab, s, t, hs, ht, by rw [← hm_eq, ha0]; simpa using hst⟩
      · right; right; exact ⟨ab, hab, s, t, hs, ht, by rw [← hm_eq, ha1, pow_one, hst]⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨⟨d, e⟩, hab, s, t, hs, ht, rfl⟩ | ⟨⟨d, e⟩, hab, s, t, hs, ht, rfl⟩)
    · obtain ⟨_, hs_odd, hs1⟩ := Slot_totient hs
      obtain ⟨es⟩ := Slot_units_equiv hs
      obtain ⟨e4⟩ := mulEquiv_zmod_four
      have hcop : Nat.Coprime 4 s := (Nat.coprime_two_left.mpr hs_odd).pow_left 2
      have hmul := (units_zmod_mul_coprime hcop).trans (e4.prodCongr es)
      let eProd : Multiplicative (ZMod 2) × Multiplicative (ZMod (2 * k)) ≃*
          Multiplicative (ZMod 2 × ZMod (2 * k)) :=
        { toFun := fun p => Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
          invFun := fun x => (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      exact ⟨by omega, ⟨hmul.trans eProd⟩⟩
    · have hde : d * e = k := by
        have := prod_eq_of_mem_splitList tail 1 p0 d e hab
        simpa [k, List.prod_cons] using this
      obtain ⟨_, hs_odd, hs1⟩ := Slot_totient hs
      obtain ⟨_, ht_odd, ht1⟩ := Slot_totient ht
      have hcop_st : Nat.Coprime s t := Slot_coprime_of_mul_sqf hk_odd hk_sqf hk3 hde hs ht
      have hcop_de : Nat.Coprime d e := (Nat.squarefree_mul_iff.mp (hde.symm ▸ hk_sqf)).1
      have hd_odd : Odd d := Odd.of_dvd_nat hk_odd ⟨e, hde.symm⟩
      have he_odd : Odd e := Odd.of_dvd_nat hk_odd ⟨d, by rw [mul_comm, hde]⟩
      obtain ⟨es⟩ := Slot_units_equiv hs
      obtain ⟨et⟩ := Slot_units_equiv ht
      obtain ⟨ecomb⟩ := mulEquiv_C2_C2k_of_prod hd_odd he_odd hcop_de
      rw [hde] at ecomb
      exact ⟨by nlinarith, ⟨((units_zmod_mul_coprime hcop_st).trans (es.prodCongr et)).trans ecomb⟩⟩
    · have hde : d * e = k := by
        have := prod_eq_of_mem_splitList tail 1 p0 d e hab
        simpa [k, List.prod_cons] using this
      obtain ⟨_, hs_odd, hs1⟩ := Slot_totient hs
      obtain ⟨_, ht_odd, ht1⟩ := Slot_totient ht
      have hcop_st : Nat.Coprime s t := Slot_coprime_of_mul_sqf hk_odd hk_sqf hk3 hde hs ht
      have hcop_de : Nat.Coprime d e := (Nat.squarefree_mul_iff.mp (hde.symm ▸ hk_sqf)).1
      have hd_odd : Odd d := Odd.of_dvd_nat hk_odd ⟨e, hde.symm⟩
      have he_odd : Odd e := Odd.of_dvd_nat hk_odd ⟨d, by rw [mul_comm, hde]⟩
      obtain ⟨es⟩ := Slot_units_equiv hs
      obtain ⟨et⟩ := Slot_units_equiv ht
      obtain ⟨ecomb⟩ := mulEquiv_C2_C2k_of_prod hd_odd he_odd hcop_de
      rw [hde] at ecomb
      have e2 := units_zmod_two_mul (hs_odd.mul ht_odd)
      exact ⟨by nlinarith, ⟨(e2.trans ((units_zmod_mul_coprime hcop_st).trans (es.prodCongr et))).trans ecomb⟩⟩

lemma slot_mul_inj {p0 d e d' e' s t s' t' : ℕ}
    (hp0_p : p0.Prime)
    (hs : Slot d s) (ht : Slot e t) (hs' : Slot d' s') (ht' : Slot e' t')
    (hcop : Nat.Coprime s t) (hcop' : Nat.Coprime s' t')
    (hnd : ¬ p0 ∣ d) (he : p0 ∣ e) (hnd' : ¬ p0 ∣ d') (he' : p0 ∣ e')
    (heq : s * t = s' * t') : s = s' ∧ t = t' := by
  obtain ⟨p, a, hpp, _, ha, rfl⟩ := Slot_isPrimePow hs
  obtain ⟨q, b, hqp, _, hb, rfl⟩ := Slot_isPrimePow ht
  obtain ⟨p', a', hpp', _, ha', rfl⟩ := Slot_isPrimePow hs'
  obtain ⟨q', b', hqp', _, hb', rfl⟩ := Slot_isPrimePow ht'
  have hp_dvd : p ∣ p' ^ a' * q' ^ b' := by
    rw [← heq]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hp_eq : p = p' ∨ p = q' := by
    rcases hpp.dvd_mul.mp hp_dvd with h1 | h2
    · left; exact (hpp'.eq_one_or_self_of_dvd p (hpp.dvd_of_dvd_pow h1)).resolve_left hpp.ne_one
    · right; exact (hqp'.eq_one_or_self_of_dvd p (hpp.dvd_of_dvd_pow h2)).resolve_left hpp.ne_one
  have hfac : ∀ r x y z w : ℕ, r.Prime → 0 < x → 0 < y → 0 < z → 0 < w →
      Nat.Coprime (r ^ x) z → Nat.Coprime (r ^ y) w →
      r ^ x * z = r ^ y * w → r ^ x = r ^ y ∧ z = w := by
    intro r x y z w hr hx hy hz hw hcz hcw hmul
    have hnr_z : ¬ r ∣ z := by
      intro hrz
      have : r ∣ Nat.gcd (r ^ x) z := Nat.dvd_gcd (dvd_pow_self r (by omega)) hrz
      rw [hcz.gcd_eq_one] at this; exact hr.not_dvd_one this
    have hnr_w : ¬ r ∣ w := by
      intro hrw
      have : r ∣ Nat.gcd (r ^ y) w := Nat.dvd_gcd (dvd_pow_self r (by omega)) hrw
      rw [hcw.gcd_eq_one] at this; exact hr.not_dvd_one this
    have hfx : (r ^ x * z).factorization r = x := by
      rw [Nat.factorization_mul (pow_ne_zero x hr.ne_zero) (by omega), Finsupp.add_apply,
        hr.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnr_z, add_zero]
    have hfy : (r ^ y * w).factorization r = y := by
      rw [Nat.factorization_mul (pow_ne_zero y hr.ne_zero) (by omega), Finsupp.add_apply,
        hr.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnr_w, add_zero]
    have hxy : x = y := by rw [← hfx, hmul, hfy]
    subst hxy
    refine ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos hr.pos x) hmul⟩
  rcases hp_eq with rfl | rfl
  · exact hfac p a a' (q ^ b) (q' ^ b') hpp ha ha' (pow_pos hqp.pos b) (pow_pos hqp'.pos b') hcop hcop' heq
  · have hswap : p ^ a * q ^ b = p ^ b' * p' ^ a' := by rw [heq, mul_comm]
    obtain ⟨h1, _⟩ := hfac p a b' (q ^ b) (p' ^ a') hpp ha hb' (pow_pos hqp.pos b) (pow_pos hpp'.pos a') hcop hcop'.symm hswap
    have htd : (p ^ a).totient = 2 * d := (Slot_totient hs).1
    have hte' : (p ^ b').totient = 2 * e' := (Slot_totient ht').1
    rw [h1, hte'] at htd
    have hde' : d = e' := by omega
    rw [hde'] at hnd
    exact absurd he' hnd

theorem numSol_eq_sum {p0 : ℕ} {tail : List ℕ}
    (hpw : (p0 :: tail).Pairwise (· < ·))
    (hpr : ∀ p ∈ p0 :: tail, p.Prime ∧ Odd p)
    (hk3 : 3 < (p0 :: tail).prod) :
    numSol (p0 :: tail).prod =
      slotCount (p0 :: tail).prod +
        ((splitList tail 1 p0).map fun ab => 2 * slotCount ab.1 * slotCount ab.2).sum := by
  classical
  set k := (p0 :: tail).prod
  have hk_sqf : Squarefree k := squarefree_of_pairwise_primes (p0 :: tail) hpw (fun p hp => (hpr p hp).1)
  have hk_odd : Odd k := odd_prod_of_odd (p0 :: tail) (fun p hp => (hpr p hp).2)
  have hp0_p : p0.Prime := (hpr p0 (by simp)).1
  have hpw' := hpw
  rw [List.pairwise_cons] at hpw'
  have hnot_p0_tail : ∀ r ∈ tail, ¬ p0 ∣ r := by
    intro r hr hp0r
    rcases (hpr r (by simp [hr])).1.eq_one_or_self_of_dvd p0 hp0r with h1 | hEq
    · exact hp0_p.ne_one h1
    · exact lt_irrefl _ (hEq ▸ hpw'.1 r hr)
  have hnot_p0_d : ∀ ab ∈ splitList tail 1 p0, ¬ p0 ∣ ab.1 ∧ p0 ∣ ab.2 := by
    intro ⟨d, e⟩ hab
    obtain ⟨_, h2, h3⟩ := dvd_of_mem_splitList tail 1 p0 d e hab
    refine ⟨?_, h2⟩
    intro hp0d
    have hp0t : p0 ∣ tail.prod := by
      have := dvd_trans hp0d h3; simpa using this
    obtain ⟨r, hr, hp0r⟩ := prime_dvd_list_prod hp0_p tail hp0t
    exact hnot_p0_tail r hr hp0r
  set S4 : Set ℕ := {m | ∃ s, Slot k s ∧ m = 4 * s}
  set Sodd : Set ℕ := {m | ∃ ab ∈ splitList tail 1 p0, ∃ s t, Slot ab.1 s ∧ Slot ab.2 t ∧ m = s * t}
  set Stwo : Set ℕ := {m | ∃ ab ∈ splitList tail 1 p0, ∃ s t, Slot ab.1 s ∧ Slot ab.2 t ∧ m = 2 * (s * t)}
  have hsol_eq : {m : ℕ | 0 < m ∧ Nonempty ((ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * k)))} =
      S4 ∪ (Sodd ∪ Stwo) := by
    ext m
    have hiff := mem_sol_iff_of_odd_sqf hpw hpr hk3 m
    change (0 < m ∧ Nonempty ((ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * k)))) ↔
      m ∈ S4 ∨ m ∈ Sodd ∨ m ∈ Stwo
    exact hiff
  have hS4_mod : ∀ m ∈ S4, m % 4 = 0 := by rintro m ⟨s, _, rfl⟩; omega
  have hSodd_mod : ∀ m ∈ Sodd, m % 2 = 1 := by
    rintro m ⟨_, _, s, t, hs, ht, rfl⟩
    obtain ⟨r, hr⟩ := (Slot_totient hs).2.1.mul (Slot_totient ht).2.1
    omega
  have hStwo_mod : ∀ m ∈ Stwo, m % 4 = 2 := by
    rintro m ⟨_, _, s, t, hs, ht, rfl⟩
    obtain ⟨r, hr⟩ := (Slot_totient hs).2.1.mul (Slot_totient ht).2.1
    omega
  have hdisj1 : Disjoint S4 (Sodd ∪ Stwo) := by
    rw [Set.disjoint_left]
    intro m hm4 hm12
    have h4 := hS4_mod m hm4
    rcases hm12 with h1 | h2
    · have := hSodd_mod m h1; omega
    · have := hStwo_mod m h2; omega
  have hdisj2 : Disjoint Sodd Stwo := by
    rw [Set.disjoint_left]
    intro m h1 h2
    have := hSodd_mod m h1; have := hStwo_mod m h2; omega
  have hSlot_fin : ∀ d, {s : ℕ | Slot d s}.Finite := by
    intro d
    have hsub : {s : ℕ | Slot d s} ⊆ {2 * d + 1} ∪ {s | ∃ p, p.Prime ∧ Odd p ∧ p * (p - 1) = 2 * d ∧ s = p ^ 2} := by
      intro s hs
      rcases hs with ⟨rfl, _⟩ | h
      · exact Or.inl rfl
      · exact Or.inr h
    apply Set.Finite.subset _ hsub
    apply (Set.finite_singleton _).union
    by_cases hex : ∃ p, p.Prime ∧ Odd p ∧ p * (p - 1) = 2 * d
    · obtain ⟨p, hp, _, hmul⟩ := hex
      exact (Set.finite_singleton (p ^ 2)).subset (by
        rintro s ⟨q, hq, _, hqmul, rfl⟩
        have := prime_mul_pred_inj hq.one_le hp.one_le (hqmul.trans hmul.symm)
        simp [this])
    · have : {s | ∃ p, p.Prime ∧ Odd p ∧ p * (p - 1) = 2 * d ∧ s = p ^ 2} = ∅ := by
        ext s; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨p, hp, ho, hm, _⟩; exact hex ⟨p, hp, ho, hm⟩
      rw [this]; exact Set.finite_empty
  have hS4_eq : S4 = (fun s => 4 * s) '' {s | Slot k s} := by
    ext m; simp [S4, eq_comm]
  have hS4_fin : S4.Finite := by rw [hS4_eq]; exact (hSlot_fin k).image _
  have hS4_card : S4.ncard = slotCount k := by
    rw [hS4_eq, Set.ncard_image_of_injective _ (fun a b h => by omega), ncard_Slot]
  let pairSet (ab : ℕ × ℕ) : Set ℕ := (fun p : ℕ × ℕ => p.1 * p.2) '' ({s | Slot ab.1 s} ×ˢ {t | Slot ab.2 t})
  have hpairSet_fin : ∀ ab, (pairSet ab).Finite := fun ab =>
    ((hSlot_fin ab.1).prod (hSlot_fin ab.2)).image _
  have hpairSet_card : ∀ ab ∈ splitList tail 1 p0, (pairSet ab).ncard = slotCount ab.1 * slotCount ab.2 := by
    intro ⟨d, e⟩ hab
    have hde : d * e = k := by
      have := prod_eq_of_mem_splitList tail 1 p0 d e hab
      simpa [k, List.prod_cons] using this
    have hnd := hnot_p0_d (d, e) hab
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ({s | Slot d s} ×ˢ {t | Slot e t}) := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ heq
      have hcop := Slot_coprime_of_mul_sqf hk_odd hk_sqf hk3 hde hs ht
      have hcop' := Slot_coprime_of_mul_sqf hk_odd hk_sqf hk3 hde hs' ht'
      obtain ⟨rfl, rfl⟩ := slot_mul_inj hp0_p hs ht hs' ht' hcop hcop' hnd.1 hnd.2 hnd.1 hnd.2 heq
      rfl
    rw [Set.ncard_image_of_injOn hinj, Set.ncard_prod, ncard_Slot, ncard_Slot]
  have hpairSet_disj : ∀ ab ∈ splitList tail 1 p0, ∀ ab' ∈ splitList tail 1 p0,
      ab ≠ ab' → Disjoint (pairSet ab) (pairSet ab') := by
    intro ⟨d, e⟩ hab ⟨d', e'⟩ hab' hne
    rw [Set.disjoint_left]
    rintro m ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ ⟨⟨s', t'⟩, ⟨hs', ht'⟩, heq⟩
    have hde : d * e = k := by simpa [k, List.prod_cons] using prod_eq_of_mem_splitList tail 1 p0 d e hab
    have hde' : d' * e' = k := by simpa [k, List.prod_cons] using prod_eq_of_mem_splitList tail 1 p0 d' e' hab'
    have hcop := Slot_coprime_of_mul_sqf hk_odd hk_sqf hk3 hde hs ht
    have hcop' := Slot_coprime_of_mul_sqf hk_odd hk_sqf hk3 hde' hs' ht'
    have hnd := hnot_p0_d (d, e) hab
    have hnd' := hnot_p0_d (d', e') hab'
    have hst_eq := slot_mul_inj hp0_p hs ht hs' ht' hcop hcop' hnd.1 hnd.2 hnd'.1 hnd'.2 heq.symm
    have hd_eq : d = d' := by
      have h1 := (Slot_totient hs).1; have h2 := (Slot_totient hs').1
      rw [hst_eq.1] at h1; omega
    have he_eq : e = e' := by
      have h1 := (Slot_totient ht).1; have h2 := (Slot_totient ht').1
      rw [hst_eq.2] at h1; omega
    exact hne (Prod.ext hd_eq he_eq)
  have hSodd_eq : Sodd = ⋃ ab ∈ splitList tail 1 p0, pairSet ab := by
    ext m
    simp only [Sodd, pairSet, Set.mem_iUnion, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨a, b, hab, s, t, hs, ht, rfl⟩; exact ⟨a, b, hab, s, t, ⟨hs, ht⟩, rfl⟩
    · rintro ⟨a, b, hab, s, t, ⟨hs, ht⟩, rfl⟩; exact ⟨a, b, hab, s, t, hs, ht, rfl⟩
  have hSodd_fin : Sodd.Finite := by
    rw [hSodd_eq]
    exact (List.finite_toSet (splitList tail 1 p0)).biUnion (fun ab _ => hpairSet_fin ab)
  have hnodup : (splitList tail 1 p0).Nodup :=
    nodup_splitList tail 1 p0 hpw'.2 (fun r hr => (hpr r (by simp [hr])).1)
      (fun r hr h1 => (hpr r (by simp [hr])).1.not_dvd_one h1)
  have hlist_ncard : ∀ l : List (ℕ × ℕ), l.Nodup → (∀ x ∈ l, x ∈ splitList tail 1 p0) →
      (⋃ ab ∈ l, pairSet ab).ncard = (l.map fun ab => (pairSet ab).ncard).sum := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a as ih =>
      intro hnd hsub
      rw [List.nodup_cons] at hnd
      have hunion : (⋃ ab ∈ a :: as, pairSet ab) = pairSet a ∪ (⋃ ab ∈ as, pairSet ab) := by
        ext x; simp
      have hdisj : Disjoint (pairSet a) (⋃ ab ∈ as, pairSet ab) := by
        rw [Set.disjoint_iUnion_right]
        intro b
        rw [Set.disjoint_iUnion_right]
        intro hb
        exact hpairSet_disj a (hsub a (by simp)) b (hsub b (by simp [hb])) (fun h => hnd.1 (h ▸ hb))
      have hfin_as : (⋃ ab ∈ as, pairSet ab).Finite :=
        (List.finite_toSet as).biUnion (fun ab _ => hpairSet_fin ab)
      rw [hunion, Set.ncard_union_eq hdisj (hpairSet_fin a) hfin_as,
        ih hnd.2 (fun x hx => hsub x (by simp [hx])), List.map_cons, List.sum_cons]
  have hSodd_card : Sodd.ncard = ((splitList tail 1 p0).map fun ab => slotCount ab.1 * slotCount ab.2).sum := by
    rw [hSodd_eq, hlist_ncard _ hnodup (fun _ h => h)]
    congr 1
    exact List.map_congr_left (fun ab hab => hpairSet_card ab hab)
  have hStwo_eq : Stwo = (fun x => 2 * x) '' Sodd := by
    ext m
    simp only [Stwo, Sodd, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨ab, hab, s, t, hs, ht, rfl⟩; exact ⟨s * t, ⟨ab, hab, s, t, hs, ht, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨ab, hab, s, t, hs, ht, rfl⟩, rfl⟩; exact ⟨ab, hab, s, t, hs, ht, rfl⟩
  have hStwo_fin : Stwo.Finite := by rw [hStwo_eq]; exact hSodd_fin.image _
  have hStwo_card : Stwo.ncard = Sodd.ncard := by
    rw [hStwo_eq, Set.ncard_image_of_injective _ (fun a b h => by omega)]
  unfold numSol
  rw [hsol_eq, Set.ncard_union_eq hdisj1 hS4_fin (hSodd_fin.union hStwo_fin),
    Set.ncard_union_eq hdisj2 hSodd_fin hStwo_fin, hS4_card, hStwo_card, hSodd_card]
  have h2sum : ∀ l : List (ℕ × ℕ),
      (l.map fun ab => slotCount ab.1 * slotCount ab.2).sum +
      (l.map fun ab => slotCount ab.1 * slotCount ab.2).sum =
      (l.map fun ab => 2 * slotCount ab.1 * slotCount ab.2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons]; linarith
  rw [h2sum]

/-! ## Part 3: Checker definitions and soundness -/

def checkPrimeChunk (tree : QTree) (depth : ℕ) (start : ℕ) : List (ℕ × List ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | e :: rest => tree.get depth start == e.1 && checkPock e && checkPrimeChunk tree depth (start + 1) rest

lemma checkPrimeChunk_sound (tree : QTree) (depth : ℕ) :
    ∀ start l, checkPrimeChunk tree depth start l = true →
      ∀ i, start ≤ i → i < start + l.length → (tree.get depth i).Prime
  | _, [], _, _, hi1, hi2 => by simp at hi2; omega
  | start, e :: rest, h, i, hi1, hi2 => by
    simp only [checkPrimeChunk, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
    · rw [h.1.1]; exact prime_of_checkPock h.1.2
    · apply checkPrimeChunk_sound tree depth (start + 1) rest h.2 i (by omega)
      simp only [List.length_cons] at hi2; omega

def sqTargets (k : ℕ) (ps : List ℕ) : List ℕ :=
  (ps.filter fun p => p % 4 == 3 && k % ((p - 1) / 2) == 0).map fun p => p * (p - 1) / 2

def hasSqTarget (sqts : List ℕ) (maxSq d : ℕ) : Bool :=
  d ≤ maxSq && sqts.any (· == d)

lemma hasSqTarget_iff {k d maxSq : ℕ} {ps : List ℕ}
    (hpr : ∀ p ∈ ps, p.Prime ∧ Odd p) (hk : k = ps.prod) (hd_dvd : d ∣ k)
    (hmax : ∀ x ∈ sqTargets k ps, x ≤ maxSq) :
    hasSqTarget (sqTargets k ps) maxSq d = true ↔ ∃ p, p.Prime ∧ Odd p ∧ p * (p - 1) = 2 * d := by
  simp only [hasSqTarget, sqTargets, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    beq_iff_eq, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_, _, ⟨p, ⟨hp_mem, hp_mod4, _⟩, rfl⟩, hdeq⟩
    obtain ⟨hpp, hp_odd⟩ := hpr p hp_mem
    refine ⟨p, hpp, hp_odd, ?_⟩
    have heven : 2 ∣ p * (p - 1) := by
      rcases hp_odd with ⟨r, rfl⟩; exact dvd_mul_of_dvd_right ⟨r, by omega⟩ _
    omega
  · rintro ⟨p, hpp, hp_odd, hpmul⟩
    have hpd : p ∣ d := (Nat.coprime_two_right.mpr hp_odd).dvd_of_dvd_mul_left ⟨p - 1, hpmul.symm⟩
    have hpk : p ∣ ps.prod := hk ▸ dvd_trans hpd hd_dvd
    obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_list_prod hpp ps hpk
    have hp_mem : p ∈ ps := by
      rcases (hpr q hq_mem).1.eq_one_or_self_of_dvd p hpq with h1 | rfl
      · exact absurd h1 hpp.ne_one
      · exact hq_mem
    have hdk_odd : Odd d := Odd.of_dvd_nat (hk ▸ odd_prod_of_odd ps (fun q hq => (hpr q hq).2)) hd_dvd
    have hp_mod4 : p % 4 = 3 := by
      rcases hp_odd with ⟨r, rfl⟩
      rcases hdk_odd with ⟨s, hs⟩
      have hmul2 : (2 * r + 1) * (2 * r) = 2 * (2 * s + 1) := by simpa [hs] using hpmul
      have hmul1 : (2 * r + 1) * r = 2 * s + 1 := by linarith
      have hr_odd : r % 2 = 1 := by
        by_contra h0
        have hr2 : 2 ∣ r := by omega
        have : 2 ∣ (2 * r + 1) * r := dvd_mul_of_dvd_right hr2 _
        omega
      omega
    have hhalf_dvd : (p - 1) / 2 ∣ k := by
      have hp1 : 2 * ((p - 1) / 2) = p - 1 := by omega
      have h1 : p * ((p - 1) / 2) = d := by
        have h2 : 2 * (p * ((p - 1) / 2)) = 2 * d := by
          calc 2 * (p * ((p - 1) / 2)) = p * (2 * ((p - 1) / 2)) := by ring
            _ = p * (p - 1) := by rw [hp1]
            _ = 2 * d := hpmul
        omega
      exact dvd_trans ⟨p, by rw [mul_comm, h1]⟩ hd_dvd
    have hmem_sq : d ∈ sqTargets k ps := by
      simp only [sqTargets, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
      exact ⟨p, ⟨hp_mem, hp_mod4, Nat.mod_eq_zero_of_dvd hhalf_dvd⟩, by rw [hpmul]; omega⟩
    refine ⟨hmax d hmem_sq, d, ?_, rfl⟩
    exact ⟨p, ⟨hp_mem, hp_mod4, Nat.mod_eq_zero_of_dvd hhalf_dvd⟩, by rw [hpmul]; omega⟩

def checkSide (tree : QTree) (depth limit : ℕ) (v : ℕ) (tag : ℕ × ℕ) : Option ℕ :=
  if tag.1 == 1 then
    if tag.2 < limit && tree.get depth tag.2 == v then some 1 else none
  else
    if (if tag.2 == 0 then hasSmall v else isDiv tag.2 v) then some 0 else none

lemma checkSide_sound {tree : QTree} {depth limit v r : ℕ} {tag : ℕ × ℕ}
    (htree : ∀ i < limit, (tree.get depth i).Prime)
    (h : checkSide tree depth limit v tag = some r) :
    r = if v.Prime then 1 else 0 := by
  unfold checkSide at h
  by_cases h1 : (tag.1 == 1) = true
  · rw [if_pos h1] at h
    by_cases h2 : (tag.2 < limit && tree.get depth tag.2 == v) = true
    · rw [if_pos h2] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
      have hr : r = 1 := (Option.some.inj h).symm
      have hvp : v.Prime := h2.2 ▸ htree tag.2 h2.1
      rw [hr, if_pos hvp]
    · rw [if_neg h2] at h; cases h
  · rw [if_neg h1] at h
    by_cases h3 : (if (tag.2 == 0) = true then hasSmall v else isDiv tag.2 v) = true
    · rw [if_pos h3] at h
      have hr : r = 0 := (Option.some.inj h).symm
      have hvnp : ¬ v.Prime := by
        by_cases ht0 : (tag.2 == 0) = true
        · rw [if_pos ht0] at h3; exact not_prime_of_hasSmall h3
        · rw [if_neg ht0] at h3; exact not_prime_of_isDiv h3
      rw [hr, if_neg hvnp]
    · rw [if_neg h3] at h; cases h

def checkZeroLeaf (sqd sqe : Bool) (vd ve idx : ℕ) (comps : List (ℕ × ℕ × ℕ)) :
    Option (List (ℕ × ℕ × ℕ)) :=
  match comps with
  | (cIdx, side, f) :: cRest =>
    if cIdx == idx then
      let ok := if side == 0 then !sqd && isDiv f vd else !sqe && isDiv f ve
      if ok then some cRest else none
    else
      if (!sqd && hasSmall vd) || (!sqe && hasSmall ve) then some comps else none
  | [] =>
    if (!sqd && hasSmall vd) || (!sqe && hasSmall ve) then some [] else none

lemma checkZeroLeaf_sound {sqd sqe : Bool} {vd ve idx : ℕ} {comps c' : List (ℕ × ℕ × ℕ)}
    (h : checkZeroLeaf sqd sqe vd ve idx comps = some c') :
    (sqd = false ∧ ¬ vd.Prime) ∨ (sqe = false ∧ ¬ ve.Prime) := by
  have hsm : ((!sqd && hasSmall vd) || (!sqe && hasSmall ve)) = true →
      (sqd = false ∧ ¬ vd.Prime) ∨ (sqe = false ∧ ¬ ve.Prime) := by
    intro h0
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h0
    rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1, not_prime_of_hasSmall h2⟩
    · right; exact ⟨h1, not_prime_of_hasSmall h2⟩
  cases comps with
  | nil =>
    unfold checkZeroLeaf at h
    dsimp only at h
    by_cases h0 : ((!sqd && hasSmall vd) || (!sqe && hasSmall ve)) = true
    · exact hsm h0
    · rw [if_neg h0] at h; cases h
  | cons c cRest =>
    rcases c with ⟨cIdx, side, f⟩
    unfold checkZeroLeaf at h
    dsimp only at h
    by_cases hc : (cIdx == idx) = true
    · rw [if_pos hc] at h
      by_cases hok : (if (side == 0) = true then !sqd && isDiv f vd else !sqe && isDiv f ve) = true
      · by_cases hs : (side == 0) = true
        · rw [if_pos hs] at hok
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
          left; exact ⟨hok.1, not_prime_of_isDiv hok.2⟩
        · rw [if_neg hs] at hok
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
          right; exact ⟨hok.1, not_prime_of_isDiv hok.2⟩
      · rw [if_neg hok] at h; cases h
    · rw [if_neg hc] at h
      by_cases h0 : ((!sqd && hasSmall vd) || (!sqe && hasSmall ve)) = true
      · exact hsm h0
      · rw [if_neg h0] at h; cases h

def checkPairsFast (tree : QTree) (depth limit : ℕ) (sqts : List ℕ) (maxSq : ℕ) :
    List ℕ → ℕ → ℕ → ℕ → List (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) → List (ℕ × ℕ × ℕ) →
    Option (ℕ × List (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ × ℕ))
  | [], d, e, idx, wins, comps =>
    let vd := 2 * d + 1
    let ve := 2 * e + 1
    let sqd := hasSqTarget sqts maxSq d
    let sqe := hasSqTarget sqts maxSq e
    match wins with
    | (wIdx, td, te) :: wRest =>
      if wIdx == idx then
        match checkSide tree depth limit vd td, checkSide tree depth limit ve te with
        | some pd, some pe =>
          let cd := pd + if sqd then 1 else 0
          let ce := pe + if sqe then 1 else 0
          some (2 * cd * ce, wRest, comps)
        | _, _ => none
      else
        match checkZeroLeaf sqd sqe vd ve idx comps with
        | some c' => some (0, wins, c')
        | none => none
    | [] =>
      match checkZeroLeaf sqd sqe vd ve idx comps with
      | some c' => some (0, [], c')
      | none => none
  | q :: qs, d, e, idx, wins, comps =>
    match checkPairsFast tree depth limit sqts maxSq qs d (e * q) (2 * idx) wins comps with
    | none => none
    | some (c1, w1, cs1) =>
      match checkPairsFast tree depth limit sqts maxSq qs (d * q) e (2 * idx + 1) w1 cs1 with
      | none => none
      | some (c2, w2, cs2) => some (c1 + c2, w2, cs2)

lemma checkPairsFast_sound (tree : QTree) (depth limit : ℕ) (ps : List ℕ) (maxSq : ℕ)
    (htree : ∀ i < limit, (tree.get depth i).Prime)
    (hpr : ∀ p ∈ ps, p.Prime ∧ Odd p)
    (hmax : ∀ x ∈ sqTargets ps.prod ps, x ≤ maxSq) :
    ∀ qs d e idx wins comps cnt w' c',
      d * e * qs.prod = ps.prod →
      checkPairsFast tree depth limit (sqTargets ps.prod ps) maxSq qs d e idx wins comps = some (cnt, w', c') →
      cnt = ((splitList qs d e).map fun ab => 2 * slotCount ab.1 * slotCount ab.2).sum
  | [], d, e, idx, wins, comps, cnt, w', c', hprod, h => by
    simp only [List.prod_nil, mul_one] at hprod
    have hd_dvd : d ∣ ps.prod := ⟨e, hprod.symm⟩
    have he_dvd : e ∣ ps.prod := ⟨d, by rw [mul_comm, hprod]⟩
    have hsqd := hasSqTarget_iff hpr rfl hd_dvd hmax
    have hsqe := hasSqTarget_iff hpr rfl he_dvd hmax
    have hkill : (hasSqTarget (sqTargets ps.prod ps) maxSq d = false ∧ ¬ (2 * d + 1).Prime) ∨
                 (hasSqTarget (sqTargets ps.prod ps) maxSq e = false ∧ ¬ (2 * e + 1).Prime) →
                 0 = 2 * slotCount d * slotCount e := by
      rintro (⟨hnsq, hnp⟩ | ⟨hnsq, hnp⟩)
      · have hslot0 : slotCount d = 0 := by
          unfold slotCount
          rw [if_neg hnp, if_neg (by rw [← hsqd]; simp [hnsq])]
        simp [hslot0]
      · have hslot0 : slotCount e = 0 := by
          unfold slotCount
          rw [if_neg hnp, if_neg (by rw [← hsqe]; simp [hnsq])]
        simp [hslot0]
    simp only [splitList, List.map_singleton, List.sum_singleton]
    unfold checkPairsFast at h
    cases wins with
    | cons w wRest =>
      rcases w with ⟨wIdx, td, te⟩
      dsimp only at h
      by_cases hw : (wIdx == idx) = true
      · rw [if_pos hw] at h
        cases hsd : checkSide tree depth limit (2 * d + 1) td with
        | none => rw [hsd] at h; simp at h
        | some pd =>
          cases hse : checkSide tree depth limit (2 * e + 1) te with
          | none => rw [hsd, hse] at h; simp at h
          | some pe =>
            rw [hsd, hse] at h
            have hcnt : cnt = 2 * (pd + if hasSqTarget (sqTargets ps.prod ps) maxSq d = true then 1 else 0) *
                (pe + if hasSqTarget (sqTargets ps.prod ps) maxSq e = true then 1 else 0) :=
              (Prod.mk.inj (Option.some.inj h)).1.symm
            rw [hcnt, checkSide_sound htree hsd, checkSide_sound htree hse]
            have hcd : (if (2 * d + 1).Prime then 1 else 0) +
                (if hasSqTarget (sqTargets ps.prod ps) maxSq d = true then 1 else 0) = slotCount d := by
              unfold slotCount; congr 1
              by_cases hb : hasSqTarget (sqTargets ps.prod ps) maxSq d = true
              · rw [if_pos hb, if_pos (hsqd.mp hb)]
              · rw [if_neg hb, if_neg (fun hx => hb (hsqd.mpr hx))]
            have hce : (if (2 * e + 1).Prime then 1 else 0) +
                (if hasSqTarget (sqTargets ps.prod ps) maxSq e = true then 1 else 0) = slotCount e := by
              unfold slotCount; congr 1
              by_cases hb : hasSqTarget (sqTargets ps.prod ps) maxSq e = true
              · rw [if_pos hb, if_pos (hsqe.mp hb)]
              · rw [if_neg hb, if_neg (fun hx => hb (hsqe.mpr hx))]
            rw [hcd, hce]
      · rw [if_neg hw] at h
        cases hz : checkZeroLeaf (hasSqTarget (sqTargets ps.prod ps) maxSq d)
            (hasSqTarget (sqTargets ps.prod ps) maxSq e) (2 * d + 1) (2 * e + 1) idx comps with
        | none => rw [hz] at h; simp at h
        | some c0 =>
          rw [hz] at h
          have hcnt : cnt = 0 := (Prod.mk.inj (Option.some.inj h)).1.symm
          rw [hcnt]; exact hkill (checkZeroLeaf_sound hz)
    | nil =>
      dsimp only at h
      cases hz : checkZeroLeaf (hasSqTarget (sqTargets ps.prod ps) maxSq d)
          (hasSqTarget (sqTargets ps.prod ps) maxSq e) (2 * d + 1) (2 * e + 1) idx comps with
      | none => rw [hz] at h; simp at h
      | some c0 =>
        rw [hz] at h
        have hcnt : cnt = 0 := (Prod.mk.inj (Option.some.inj h)).1.symm
        rw [hcnt]; exact hkill (checkZeroLeaf_sound hz)
  | q :: qs, d, e, idx, wins, comps, cnt, w', c', hprod, h => by
    unfold checkPairsFast at h
    cases h1 : checkPairsFast tree depth limit (sqTargets ps.prod ps) maxSq qs d (e * q) (2 * idx) wins comps with
    | none => rw [h1] at h; simp at h
    | some r1 =>
      rcases r1 with ⟨c1, w1, cs1⟩
      rw [h1] at h; dsimp only at h
      cases h2 : checkPairsFast tree depth limit (sqTargets ps.prod ps) maxSq qs (d * q) e (2 * idx + 1) w1 cs1 with
      | none => rw [h2] at h; simp at h
      | some r2 =>
        rcases r2 with ⟨c2, w2, cs2⟩
        rw [h2] at h
        have hcnt : cnt = c1 + c2 := (Prod.mk.inj (Option.some.inj h)).1.symm
        have hp1 : d * (e * q) * qs.prod = ps.prod := by rw [List.prod_cons] at hprod; linarith
        have hp2 : d * q * e * qs.prod = ps.prod := by rw [List.prod_cons] at hprod; linarith
        have ih1 := checkPairsFast_sound tree depth limit ps maxSq htree hpr hmax qs d (e * q) (2 * idx) wins comps c1 w1 cs1 hp1 h1
        have ih2 := checkPairsFast_sound tree depth limit ps maxSq htree hpr hmax qs (d * q) e (2 * idx + 1) w1 cs1 c2 w2 cs2 hp2 h2
        rw [hcnt, ih1, ih2]
        simp [splitList, List.map_append, List.sum_append]

def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

lemma le_listMax : ∀ l x, x ∈ l → x ≤ listMax l
  | [], _, h => by simp at h
  | a :: as, x, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_listMax as x h) (le_max_right _ _)

def checkEntryFast (tree : QTree) (depth limit : ℕ) (n : ℕ) (ps : List ℕ) (top : ℕ × ℕ)
    (wins : List (ℕ × (ℕ × ℕ) × (ℕ × ℕ))) (comps : List (ℕ × ℕ × ℕ)) : Bool :=
  match ps with
  | p0 :: tail =>
    let k := ps.prod
    let sqts := sqTargets k ps
    let maxSq := listMax sqts
    checkChain ps &&
    ps.all (fun p => isSmallPrime p && p % 2 == 1) &&
    3 < k &&
    match checkSide tree depth limit (2 * k + 1) top with
    | none => false
    | some pk =>
      let topCnt := pk + if hasSqTarget sqts maxSq k then 1 else 0
      match checkPairsFast tree depth limit sqts maxSq tail 1 p0 0 wins comps with
      | some (pairCnt, [], []) => topCnt + pairCnt == n
      | _ => false
  | [] => false

theorem checkEntryFast_sound {tree : QTree} {depth limit n : ℕ} {ps : List ℕ} {top : ℕ × ℕ}
    {wins : List (ℕ × (ℕ × ℕ) × (ℕ × ℕ))} {comps : List (ℕ × ℕ × ℕ)}
    (htree : ∀ i < limit, (tree.get depth i).Prime)
    (h : checkEntryFast tree depth limit n ps top wins comps = true) :
    1 ≤ ps.prod ∧ numSol ps.prod = n := by
  cases ps with
  | nil => simp [checkEntryFast] at h
  | cons p0 tail =>
    dsimp only [checkEntryFast] at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hchain, hall⟩, hk3⟩, hmatch⟩
    have hpw : (p0 :: tail).Pairwise (· < ·) := chain_of_checkChain _ hchain
    have hpr : ∀ p ∈ p0 :: tail, p.Prime ∧ Odd p := by
      intro p hp
      obtain ⟨h1, h2⟩ := hall p hp
      exact ⟨prime_of_isSmallPrime h1, ⟨p / 2, by omega⟩⟩
    cases htop : checkSide tree depth limit (2 * (p0 :: tail).prod + 1) top with
    | none => rw [htop] at hmatch; simp at hmatch
    | some pk =>
      rw [htop] at hmatch; dsimp only at hmatch
      cases hpairs : checkPairsFast tree depth limit (sqTargets (p0 :: tail).prod (p0 :: tail))
          (listMax (sqTargets (p0 :: tail).prod (p0 :: tail))) tail 1 p0 0 wins comps with
      | none => rw [hpairs] at hmatch; simp at hmatch
      | some res =>
        rcases res with ⟨pairCnt, w', c'⟩
        rw [hpairs] at hmatch
        cases w' with
        | cons _ _ => simp at hmatch
        | nil =>
          cases c' with
          | cons _ _ => simp at hmatch
          | nil =>
            simp only [beq_iff_eq] at hmatch
            have hmax : ∀ x ∈ sqTargets (p0 :: tail).prod (p0 :: tail),
                x ≤ listMax (sqTargets (p0 :: tail).prod (p0 :: tail)) := le_listMax _
            have hsqk := hasSqTarget_iff hpr rfl (dvd_refl _) hmax
            have htop_eq : pk + (if hasSqTarget (sqTargets (p0 :: tail).prod (p0 :: tail))
                (listMax (sqTargets (p0 :: tail).prod (p0 :: tail))) (p0 :: tail).prod = true then 1 else 0) =
                slotCount (p0 :: tail).prod := by
              rw [checkSide_sound htree htop]
              unfold slotCount; congr 1
              by_cases hb : hasSqTarget (sqTargets (p0 :: tail).prod (p0 :: tail))
                  (listMax (sqTargets (p0 :: tail).prod (p0 :: tail))) (p0 :: tail).prod = true
              · rw [if_pos hb, if_pos (hsqk.mp hb)]
              · rw [if_neg hb, if_neg (fun hx => hb (hsqk.mpr hx))]
            have hpairs_eq := checkPairsFast_sound tree depth limit (p0 :: tail)
              (listMax (sqTargets (p0 :: tail).prod (p0 :: tail))) htree hpr hmax
              tail 1 p0 0 wins comps pairCnt [] [] (by simp [List.prod_cons]) hpairs
            refine ⟨by omega, ?_⟩
            rw [numSol_eq_sum hpw hpr hk3, ← htop_eq, ← hpairs_eq, hmatch]

/-! ## Part 4: Deduplicated Pocklington prime tree and witness certificates -/

private def qt_0_0 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 3) (QTree.L 13774931) (QTree.L 5017402391) (QTree.L 0)) (QTree.Q (QTree.L 55667) (QTree.L 47870131) (QTree.L 56272134283) (QTree.L 0)) (QTree.Q (QTree.L 624683) (QTree.L 197009671) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3295111) (QTree.L 867365467) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 2243) (QTree.L 17740867) (QTree.L 8420494811) (QTree.L 0)) (QTree.Q (QTree.L 113279) (QTree.L 67619371) (QTree.L 168957018959) (QTree.L 0)) (QTree.Q (QTree.L 1101431) (QTree.L 271062247) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4827863) (QTree.L 1293938647) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 9791) (QTree.L 26105507) (QTree.L 16629890791) (QTree.L 0)) (QTree.Q (QTree.L 224071) (QTree.L 93394159) (QTree.L 509996674903) (QTree.L 0)) (QTree.Q (QTree.L 1575731) (QTree.L 410368271) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6963919) (QTree.L 1838634491) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 26107) (QTree.L 36287759) (QTree.L 32658701191) (QTree.L 0)) (QTree.Q (QTree.L 386431) (QTree.L 129399271) (QTree.L 4945002192131) (QTree.L 0)) (QTree.Q (QTree.L 2304283) (QTree.L 560718887) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10120111) (QTree.L 2946348439) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 167) (QTree.L 14763379) (QTree.L 5835843131) (QTree.L 0)) (QTree.Q (QTree.L 68443) (QTree.L 52752019) (QTree.L 70216512367) (QTree.L 0)) (QTree.Q (QTree.L 710791) (QTree.L 210710039) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3726691) (QTree.L 948699907) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 3307) (QTree.L 19724387) (QTree.L 10119263771) (QTree.L 0)) (QTree.Q (QTree.L 137219) (QTree.L 72798727) (QTree.L 217767034759) (QTree.L 0)) (QTree.Q (QTree.L 1179179) (QTree.L 303531691) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5124263) (QTree.L 1425938411) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 13331) (QTree.L 27689839) (QTree.L 18149864191) (QTree.L 0)) (QTree.Q (QTree.L 260339) (QTree.L 99360691) (QTree.L 723761768731) (QTree.L 0)) (QTree.Q (QTree.L 1759363) (QTree.L 439208771) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7616911) (QTree.L 2064479899) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 31063) (QTree.L 38619439) (QTree.L 36634888291) (QTree.L 0)) (QTree.Q (QTree.L 435371) (QTree.L 144487591) (QTree.L 13869103686439) (QTree.L 0)) (QTree.Q (QTree.L 2477411) (QTree.L 635468263) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10908119) (QTree.L 3291514591) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 503) (QTree.L 15584479) (QTree.L 6723406691) (QTree.L 0)) (QTree.Q (QTree.L 83471) (QTree.L 56561891) (QTree.L 92732269631) (QTree.L 0)) (QTree.Q (QTree.L 820991) (QTree.L 234509731) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4123211) (QTree.L 1078429171) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 5171) (QTree.L 21375971) (QTree.L 11686362871) (QTree.L 0)) (QTree.Q (QTree.L 161591) (QTree.L 81363283) (QTree.L 278196808891) (QTree.L 0)) (QTree.Q (QTree.L 1313863) (QTree.L 334660811) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5597971) (QTree.L 1516315711) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 17291) (QTree.L 30408071) (QTree.L 23444150731) (QTree.L 0)) (QTree.Q (QTree.L 304063) (QTree.L 106398139) (QTree.L 1177650057431) (QTree.L 0)) (QTree.Q (QTree.L 1927399) (QTree.L 491157031) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8411567) (QTree.L 2290391291) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 39607) (QTree.L 42330443) (QTree.L 42099887831) (QTree.L 0)) (QTree.Q (QTree.L 509543) (QTree.L 163416683) (QTree.L 69345518432191) (QTree.L 0)) (QTree.Q (QTree.L 2672671) (QTree.L 685971859) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11757923) (QTree.L 3802236491) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1259) (QTree.L 16432571) (QTree.L 7587867211) (QTree.L 0)) (QTree.Q (QTree.L 93703) (QTree.L 62909419) (QTree.L 124262728591) (QTree.L 0)) (QTree.Q (QTree.L 960527) (QTree.L 252511711) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4481611) (QTree.L 1168688291) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 7411) (QTree.L 23787583) (QTree.L 13986860603) (QTree.L 0)) (QTree.Q (QTree.L 194371) (QTree.L 85533631) (QTree.L 368301990967) (QTree.L 0)) (QTree.Q (QTree.L 1410683) (QTree.L 369264127) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6252091) (QTree.L 1698739043) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 20747) (QTree.L 33620803) (QTree.L 26922901391) (QTree.L 0)) (QTree.Q (QTree.L 354091) (QTree.L 116939131) (QTree.L 2180286618511) (QTree.L 0)) (QTree.Q (QTree.L 2113931) (QTree.L 531125431) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9403367) (QTree.L 2630534611) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 47843) (QTree.L 45911867) (QTree.L 48378702919) (QTree.L 0)) (QTree.Q (QTree.L 559703) (QTree.L 179618363) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3016859) (QTree.L 760569811) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12802399) (QTree.L 4328001679) (QTree.L 0) (QTree.L 0))))

private def qt_0_1 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 31) (QTree.L 14133731) (QTree.L 5233555471) (QTree.L 0)) (QTree.Q (QTree.L 60763) (QTree.L 48446971) (QTree.L 58130366659) (QTree.L 0)) (QTree.Q (QTree.L 629591) (QTree.L 199980691) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3362431) (QTree.L 888457571) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 2531) (QTree.L 18636619) (QTree.L 8615485591) (QTree.L 0)) (QTree.Q (QTree.L 115963) (QTree.L 68393891) (QTree.L 182047214119) (QTree.L 0)) (QTree.Q (QTree.L 1128427) (QTree.L 278108503) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4881823) (QTree.L 1331085211) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 10847) (QTree.L 26512487) (QTree.L 16893290831) (QTree.L 0)) (QTree.Q (QTree.L 229711) (QTree.L 94351531) (QTree.L 535862857531) (QTree.L 0)) (QTree.Q (QTree.L 1630471) (QTree.L 413404531) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7065371) (QTree.L 1931531603) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 27779) (QTree.L 36606571) (QTree.L 34196949931) (QTree.L 0)) (QTree.Q (QTree.L 389819) (QTree.L 135605471) (QTree.L 6698720370343) (QTree.L 0)) (QTree.Q (QTree.L 2342671) (QTree.L 593460583) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10368931) (QTree.L 3002680591) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 223) (QTree.L 14804791) (QTree.L 6153088631) (QTree.L 0)) (QTree.Q (QTree.L 70991) (QTree.L 53501911) (QTree.L 73612311763) (QTree.L 0)) (QTree.Q (QTree.L 738583) (QTree.L 216514871) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3809963) (QTree.L 969144331) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 3571) (QTree.L 20056691) (QTree.L 10517109331) (QTree.L 0)) (QTree.Q (QTree.L 141307) (QTree.L 73883591) (QTree.L 237415188271) (QTree.L 0)) (QTree.Q (QTree.L 1220363) (QTree.L 311805391) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5275271) (QTree.L 1441796539) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 14323) (QTree.L 28234111) (QTree.L 20020251791) (QTree.L 0)) (QTree.Q (QTree.L 267671) (QTree.L 101993711) (QTree.L 783184176391) (QTree.L 0)) (QTree.Q (QTree.L 1816387) (QTree.L 449244511) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7891423) (QTree.L 2098863691) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 32423) (QTree.L 39047471) (QTree.L 37258272871) (QTree.L 0)) (QTree.Q (QTree.L 448631) (QTree.L 145910311) (QTree.L 17849883621571) (QTree.L 0)) (QTree.Q (QTree.L 2503931) (QTree.L 645846763) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11128643) (QTree.L 3412350943) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 619) (QTree.L 15815203) (QTree.L 6856001231) (QTree.L 0)) (QTree.Q (QTree.L 85331) (QTree.L 58116631) (QTree.L 101675881231) (QTree.L 0)) (QTree.Q (QTree.L 853007) (QTree.L 239646431) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4281271) (QTree.L 1101792407) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 5867) (QTree.L 22120099) (QTree.L 11823922111) (QTree.L 0)) (QTree.Q (QTree.L 164663) (QTree.L 82852771) (QTree.L 313780626391) (QTree.L 0)) (QTree.Q (QTree.L 1333991) (QTree.L 338220331) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5735731) (QTree.L 1559886511) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 17599) (QTree.L 31326439) (QTree.L 24499107491) (QTree.L 0)) (QTree.Q (QTree.L 317087) (QTree.L 108806699) (QTree.L 1383698843671) (QTree.L 0)) (QTree.Q (QTree.L 1959091) (QTree.L 507617111) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8781079) (QTree.L 2317714279) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 41999) (QTree.L 42895507) (QTree.L 43602845287) (QTree.L 0)) (QTree.Q (QTree.L 527099) (QTree.L 167357191) (QTree.L 347338420439011) (QTree.L 0)) (QTree.Q (QTree.L 2795927) (QTree.L 706640971) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12199331) (QTree.L 3902452919) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1483) (QTree.L 16546531) (QTree.L 7671770107) (QTree.L 0)) (QTree.Q (QTree.L 101531) (QTree.L 63684391) (QTree.L 130166136283) (QTree.L 0)) (QTree.Q (QTree.L 1001743) (QTree.L 257308591) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4578611) (QTree.L 1184831831) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 7591) (QTree.L 24260531) (QTree.L 14488555831) (QTree.L 0)) (QTree.Q (QTree.L 198491) (QTree.L 88892831) (QTree.L 415899121639) (QTree.L 0)) (QTree.Q (QTree.L 1440011) (QTree.L 388638223) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6359179) (QTree.L 1716021583) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 21407) (QTree.L 34343831) (QTree.L 28308567211) (QTree.L 0)) (QTree.Q (QTree.L 364183) (QTree.L 119629511) (QTree.L 2534355284371) (QTree.L 0)) (QTree.Q (QTree.L 2150383) (QTree.L 542564419) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9603931) (QTree.L 2738255111) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 51199) (QTree.L 46520399) (QTree.L 51177504379) (QTree.L 0)) (QTree.Q (QTree.L 582727) (QTree.L 183199787) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3117559) (QTree.L 772543003) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 13053191) (QTree.L 4538153231) (QTree.L 0) (QTree.L 0))))

private def qt_0_2 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 67) (QTree.L 14398231) (QTree.L 5416617623) (QTree.L 0)) (QTree.Q (QTree.L 63727) (QTree.L 49297711) (QTree.L 61981581971) (QTree.L 0)) (QTree.Q (QTree.L 661607) (QTree.L 201929911) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3489047) (QTree.L 920765119) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 2731) (QTree.L 18888871) (QTree.L 9146807671) (QTree.L 0)) (QTree.Q (QTree.L 119923) (QTree.L 71227771) (QTree.L 194256686471) (QTree.L 0)) (QTree.Q (QTree.L 1139191) (QTree.L 291504347) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4991507) (QTree.L 1349030411) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 11383) (QTree.L 26839363) (QTree.L 17107700611) (QTree.L 0)) (QTree.Q (QTree.L 236471) (QTree.L 95824411) (QTree.L 591329961223) (QTree.L 0)) (QTree.Q (QTree.L 1658623) (QTree.L 423980987) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7206131) (QTree.L 1967273491) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 29231) (QTree.L 37185019) (QTree.L 35025580591) (QTree.L 0)) (QTree.Q (QTree.L 420671) (QTree.L 139561423) (QTree.L 7576010772331) (QTree.L 0)) (QTree.Q (QTree.L 2355079) (QTree.L 599946491) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10569283) (QTree.L 3069614731) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 367) (QTree.L 15229831) (QTree.L 6212122771) (QTree.L 0)) (QTree.Q (QTree.L 73679) (QTree.L 54804839) (QTree.L 78858149371) (QTree.L 0)) (QTree.Q (QTree.L 778163) (QTree.L 222087163) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3900359) (QTree.L 1022648771) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 4463) (QTree.L 20509787) (QTree.L 10798477691) (QTree.L 0)) (QTree.Q (QTree.L 149111) (QTree.L 76863931) (QTree.L 255471331831) (QTree.L 0)) (QTree.Q (QTree.L 1240207) (QTree.L 317503187) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5430811) (QTree.L 1467153211) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 14503) (QTree.L 28467011) (QTree.L 21509385899) (QTree.L 0)) (QTree.Q (QTree.L 278071) (QTree.L 104763023) (QTree.L 886942886831) (QTree.L 0)) (QTree.Q (QTree.L 1843447) (QTree.L 462942943) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7969391) (QTree.L 2185414771) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 34511) (QTree.L 39698231) (QTree.L 39154605491) (QTree.L 0)) (QTree.Q (QTree.L 464647) (QTree.L 149454691) (QTree.L 18910913311291) (QTree.L 0)) (QTree.Q (QTree.L 2583491) (QTree.L 664963331) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11428931) (QTree.L 3555937771) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 823) (QTree.L 16057471) (QTree.L 7066895683) (QTree.L 0)) (QTree.Q (QTree.L 88427) (QTree.L 59361667) (QTree.L 107373639991) (QTree.L 0)) (QTree.Q (QTree.L 886007) (QTree.L 242677007) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4323679) (QTree.L 1111769231) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 6271) (QTree.L 22717883) (QTree.L 12756261611) (QTree.L 0)) (QTree.Q (QTree.L 178487) (QTree.L 84021991) (QTree.L 329405411063) (QTree.L 0)) (QTree.Q (QTree.L 1361831) (QTree.L 348401747) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5863859) (QTree.L 1611748139) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 18539) (QTree.L 32069311) (QTree.L 24997394423) (QTree.L 0)) (QTree.Q (QTree.L 321091) (QTree.L 110363287) (QTree.L 1622716692871) (QTree.L 0)) (QTree.Q (QTree.L 2004539) (QTree.L 519473263) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8892599) (QTree.L 2421897011) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 43891) (QTree.L 43651411) (QTree.L 44854599791) (QTree.L 0)) (QTree.Q (QTree.L 532267) (QTree.L 171081499) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 2897311) (QTree.L 716771771) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12450131) (QTree.L 4080883423) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1627) (QTree.L 17007167) (QTree.L 7986397871) (QTree.L 0)) (QTree.Q (QTree.L 106591) (QTree.L 64202711) (QTree.L 137745650407) (QTree.L 0)) (QTree.Q (QTree.L 1020163) (QTree.L 264073811) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4626007) (QTree.L 1224342211) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 8867) (QTree.L 24581327) (QTree.L 15229727059) (QTree.L 0)) (QTree.Q (QTree.L 208391) (QTree.L 90417391) (QTree.L 459348219331) (QTree.L 0)) (QTree.Q (QTree.L 1504231) (QTree.L 396388763) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6515671) (QTree.L 1744518491) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 23143) (QTree.L 35037511) (QTree.L 30110483131) (QTree.L 0)) (QTree.Q (QTree.L 370679) (QTree.L 122547911) (QTree.L 3146976417859) (QTree.L 0)) (QTree.Q (QTree.L 2227919) (QTree.L 546970139) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9695687) (QTree.L 2808682031) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 51899) (QTree.L 46920919) (QTree.L 54190888571) (QTree.L 0)) (QTree.Q (QTree.L 606299) (QTree.L 189251591) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3165163) (QTree.L 803392591) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 13335631) (QTree.L 4635918871) (QTree.L 0) (QTree.L 0))))

private def qt_0_3 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 103) (QTree.L 14695171) (QTree.L 5652468823) (QTree.L 0)) (QTree.Q (QTree.L 66463) (QTree.L 51269791) (QTree.L 64415641291) (QTree.L 0)) (QTree.Q (QTree.L 688403) (QTree.L 208911347) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3543611) (QTree.L 940869931) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 2939) (QTree.L 19291091) (QTree.L 9888460891) (QTree.L 0)) (QTree.Q (QTree.L 128591) (QTree.L 72080023) (QTree.L 207820598371) (QTree.L 0)) (QTree.Q (QTree.L 1159339) (QTree.L 296105083) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5052503) (QTree.L 1389407111) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 12211) (QTree.L 27095179) (QTree.L 17478312307) (QTree.L 0)) (QTree.Q (QTree.L 256939) (QTree.L 98507839) (QTree.L 706428884591) (QTree.L 0)) (QTree.Q (QTree.L 1708411) (QTree.L 434444011) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7436591) (QTree.L 2007365543) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 30091) (QTree.L 38279671) (QTree.L 35877389731) (QTree.L 0)) (QTree.Q (QTree.L 426427) (QTree.L 141803971) (QTree.L 9923954869687) (QTree.L 0)) (QTree.Q (QTree.L 2435863) (QTree.L 609316891) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10694531) (QTree.L 3186223811) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 439) (QTree.L 15372787) (QTree.L 6645341011) (QTree.L 0)) (QTree.Q (QTree.L 79231) (QTree.L 55785731) (QTree.L 86677149791) (QTree.L 0)) (QTree.Q (QTree.L 797611) (QTree.L 229320691) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4027811) (QTree.L 1061590531) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 4903) (QTree.L 20750371) (QTree.L 11290248971) (QTree.L 0)) (QTree.Q (QTree.L 155167) (QTree.L 78668143) (QTree.L 268786346011) (QTree.L 0)) (QTree.Q (QTree.L 1297739) (QTree.L 329464591) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5482291) (QTree.L 1486823911) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 15467) (QTree.L 29021171) (QTree.L 22916459171) (QTree.L 0)) (QTree.Q (QTree.L 286927) (QTree.L 105872911) (QTree.L 1109768045387) (QTree.L 0)) (QTree.Q (QTree.L 1905131) (QTree.L 479152147) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8139431) (QTree.L 2234161931) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 36643) (QTree.L 40584191) (QTree.L 41027109971) (QTree.L 0)) (QTree.Q (QTree.L 488567) (QTree.L 151927231) (QTree.L 31576220039911) (QTree.L 0)) (QTree.Q (QTree.L 2624623) (QTree.L 669832879) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11645899) (QTree.L 3602540371) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 967) (QTree.L 16304471) (QTree.L 7371870991) (QTree.L 0)) (QTree.Q (QTree.L 90023) (QTree.L 60940111) (QTree.L 117199265107) (QTree.L 0)) (QTree.Q (QTree.L 903527) (QTree.L 247178471) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4422211) (QTree.L 1137141391) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 6911) (QTree.L 23381359) (QTree.L 13311207911) (QTree.L 0)) (QTree.Q (QTree.L 188831) (QTree.L 84883891) (QTree.L 354759107431) (QTree.L 0)) (QTree.Q (QTree.L 1385099) (QTree.L 362572783) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6047207) (QTree.L 1656386447) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 19183) (QTree.L 33418771) (QTree.L 25517278931) (QTree.L 0)) (QTree.Q (QTree.L 336491) (QTree.L 114183731) (QTree.L 1768578867511) (QTree.L 0)) (QTree.Q (QTree.L 2046311) (QTree.L 525723199) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9004711) (QTree.L 2569304011) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 46399) (QTree.L 44803331) (QTree.L 45915216803) (QTree.L 0)) (QTree.Q (QTree.L 544919) (QTree.L 176366807) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 2927027) (QTree.L 740409671) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12577111) (QTree.L 4244183791) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1979) (QTree.L 17175203) (QTree.L 8217691483) (QTree.L 0)) (QTree.Q (QTree.L 111211) (QTree.L 66134707) (QTree.L 152407732819) (QTree.L 0)) (QTree.Q (QTree.L 1062671) (QTree.L 267046711) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4712287) (QTree.L 1258809091) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 9283) (QTree.L 25073959) (QTree.L 15495169691) (QTree.L 0)) (QTree.Q (QTree.L 221807) (QTree.L 91702931) (QTree.L 482874376531) (QTree.L 0)) (QTree.Q (QTree.L 1533643) (QTree.L 402632231) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6641527) (QTree.L 1793495887) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 24091) (QTree.L 35652163) (QTree.L 31122629539) (QTree.L 0)) (QTree.Q (QTree.L 377059) (QTree.L 124186063) (QTree.L 3782182662259) (QTree.L 0)) (QTree.Q (QTree.L 2264611) (QTree.L 556493471) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10005623) (QTree.L 2838281447) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 52859) (QTree.L 47560459) (QTree.L 54818591647) (QTree.L 0)) (QTree.Q (QTree.L 614279) (QTree.L 191180471) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3233231) (QTree.L 831320491) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 13549439) (QTree.L 4743010091) (QTree.L 0) (QTree.L 0))))

private def qt_1_0 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 7) (QTree.L 13853243) (QTree.L 5095228139) (QTree.L 0)) (QTree.Q (QTree.L 58787) (QTree.L 48054683) (QTree.L 56283773911) (QTree.L 0)) (QTree.Q (QTree.L 626011) (QTree.L 198744599) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3304291) (QTree.L 871415491) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 2311) (QTree.L 17998207) (QTree.L 8514844339) (QTree.L 0)) (QTree.Q (QTree.L 114311) (QTree.L 67792363) (QTree.L 171493752431) (QTree.L 0)) (QTree.Q (QTree.L 1109291) (QTree.L 274793611) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4834699) (QTree.L 1301163683) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 9859) (QTree.L 26171399) (QTree.L 16721923219) (QTree.L 0)) (QTree.Q (QTree.L 224467) (QTree.L 93491971) (QTree.L 523889020271) (QTree.L 0)) (QTree.Q (QTree.L 1600691) (QTree.L 410988887) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6986491) (QTree.L 1855854131) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 26183) (QTree.L 36312079) (QTree.L 32909306431) (QTree.L 0)) (QTree.Q (QTree.L 387031) (QTree.L 130150879) (QTree.L 6056004684731) (QTree.L 0)) (QTree.Q (QTree.L 2323231) (QTree.L 564152447) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10227779) (QTree.L 2953696111) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 179) (QTree.L 14772083) (QTree.L 5917272791) (QTree.L 0)) (QTree.Q (QTree.L 69191) (QTree.L 52985263) (QTree.L 70951821487) (QTree.L 0)) (QTree.Q (QTree.L 719671) (QTree.L 212375731) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3746471) (QTree.L 949621531) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 3371) (QTree.L 19831631) (QTree.L 10224036131) (QTree.L 0)) (QTree.Q (QTree.L 138139) (QTree.L 73188571) (QTree.L 219073766143) (QTree.L 0)) (QTree.Q (QTree.L 1193011) (QTree.L 304261343) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5167163) (QTree.L 1432918631) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 13399) (QTree.L 27757091) (QTree.L 18272863883) (QTree.L 0)) (QTree.Q (QTree.L 264083) (QTree.L 99474311) (QTree.L 726762206171) (QTree.L 0)) (QTree.Q (QTree.L 1766507) (QTree.L 441356891) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7678091) (QTree.L 2064763867) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 31511) (QTree.L 38838031) (QTree.L 36763356631) (QTree.L 0)) (QTree.Q (QTree.L 439583) (QTree.L 144546491) (QTree.L 14835006576391) (QTree.L 0)) (QTree.Q (QTree.L 2478631) (QTree.L 636828739) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11030111) (QTree.L 3304399099) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 547) (QTree.L 15640171) (QTree.L 6741148891) (QTree.L 0)) (QTree.Q (QTree.L 83639) (QTree.L 57054427) (QTree.L 94457521159) (QTree.L 0)) (QTree.Q (QTree.L 839087) (QTree.L 234533531) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4137563) (QTree.L 1091076559) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 5279) (QTree.L 21485543) (QTree.L 11797675891) (QTree.L 0)) (QTree.Q (QTree.L 162059) (QTree.L 81660811) (QTree.L 293724072643) (QTree.L 0)) (QTree.Q (QTree.L 1317671) (QTree.L 335576671) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5636731) (QTree.L 1518426911) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 17491) (QTree.L 30814711) (QTree.L 23455141711) (QTree.L 0)) (QTree.Q (QTree.L 305423) (QTree.L 107216539) (QTree.L 1197285350171) (QTree.L 0)) (QTree.Q (QTree.L 1929071) (QTree.L 495292799) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8690639) (QTree.L 2302689611) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 40427) (QTree.L 42584587) (QTree.L 42756851743) (QTree.L 0)) (QTree.Q (QTree.L 520031) (QTree.L 163442371) (QTree.L 89754054179791) (QTree.L 0)) (QTree.Q (QTree.L 2738191) (QTree.L 688677991) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11809799) (QTree.L 3837004211) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1303) (QTree.L 16480283) (QTree.L 7588238659) (QTree.L 0)) (QTree.Q (QTree.L 95723) (QTree.L 63171571) (QTree.L 125512048663) (QTree.L 0)) (QTree.Q (QTree.L 962303) (QTree.L 252620239) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4494491) (QTree.L 1176837091) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 7459) (QTree.L 23871563) (QTree.L 14029354483) (QTree.L 0)) (QTree.Q (QTree.L 196307) (QTree.L 85575811) (QTree.L 394054084579) (QTree.L 0)) (QTree.Q (QTree.L 1411411) (QTree.L 370431791) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6267731) (QTree.L 1707970111) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 21011) (QTree.L 33649571) (QTree.L 27162365231) (QTree.L 0)) (QTree.Q (QTree.L 355811) (QTree.L 117616711) (QTree.L 2187064392371) (QTree.L 0)) (QTree.Q (QTree.L 2114971) (QTree.L 532734511) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9453599) (QTree.L 2636521603) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 48247) (QTree.L 46208891) (QTree.L 49964192279) (QTree.L 0)) (QTree.Q (QTree.L 564979) (QTree.L 180578659) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3061631) (QTree.L 764612707) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12858847) (QTree.L 4352339083) (QTree.L 0) (QTree.L 0))))

private def qt_1_1 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 43) (QTree.L 14201903) (QTree.L 5270320511) (QTree.L 0)) (QTree.Q (QTree.L 60919) (QTree.L 48475879) (QTree.L 59593388471) (QTree.L 0)) (QTree.Q (QTree.L 639731) (QTree.L 200178707) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3387931) (QTree.L 899656271) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 2591) (QTree.L 18639787) (QTree.L 8668914959) (QTree.L 0)) (QTree.Q (QTree.L 116791) (QTree.L 68768107) (QTree.L 186167443463) (QTree.L 0)) (QTree.Q (QTree.L 1131131) (QTree.L 282186367) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4901807) (QTree.L 1339701287) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 11059) (QTree.L 26746931) (QTree.L 17031422123) (QTree.L 0)) (QTree.Q (QTree.L 230891) (QTree.L 95452163) (QTree.L 539729142811) (QTree.L 0)) (QTree.Q (QTree.L 1634011) (QTree.L 414116431) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7137131) (QTree.L 1933146671) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 28211) (QTree.L 36777047) (QTree.L 34470372091) (QTree.L 0)) (QTree.Q (QTree.L 398311) (QTree.L 136246531) (QTree.L 6810557263511) (QTree.L 0)) (QTree.Q (QTree.L 2347511) (QTree.L 598023791) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10373507) (QTree.L 3015286891) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 239) (QTree.L 15157507) (QTree.L 6176212771) (QTree.L 0)) (QTree.Q (QTree.L 71707) (QTree.L 53671619) (QTree.L 74695549111) (QTree.L 0)) (QTree.Q (QTree.L 753611) (QTree.L 216632263) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3813811) (QTree.L 997582543) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 3911) (QTree.L 20070031) (QTree.L 10555815271) (QTree.L 0)) (QTree.Q (QTree.L 144671) (QTree.L 74872591) (QTree.L 239378649511) (QTree.L 0)) (QTree.Q (QTree.L 1230631) (QTree.L 313306771) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5289311) (QTree.L 1442667227) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 14327) (QTree.L 28234571) (QTree.L 20021249623) (QTree.L 0)) (QTree.Q (QTree.L 268091) (QTree.L 102610223) (QTree.L 788871261179) (QTree.L 0)) (QTree.Q (QTree.L 1822367) (QTree.L 449418971) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7898983) (QTree.L 2099335811) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 32803) (QTree.L 39210263) (QTree.L 37876748911) (QTree.L 0)) (QTree.Q (QTree.L 457403) (QTree.L 146788643) (QTree.L 17950810835959) (QTree.L 0)) (QTree.Q (QTree.L 2551979) (QTree.L 659230727) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11221211) (QTree.L 3423357491) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 647) (QTree.L 15852271) (QTree.L 6915878971) (QTree.L 0)) (QTree.Q (QTree.L 86711) (QTree.L 58464407) (QTree.L 101953441591) (QTree.L 0)) (QTree.Q (QTree.L 861043) (QTree.L 239766143) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4291211) (QTree.L 1103375183) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 6007) (QTree.L 22136687) (QTree.L 12039948691) (QTree.L 0)) (QTree.Q (QTree.L 167191) (QTree.L 83047823) (QTree.L 314126502691) (QTree.L 0)) (QTree.Q (QTree.L 1336031) (QTree.L 340510171) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5759431) (QTree.L 1570716967) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 18043) (QTree.L 31568083) (QTree.L 24803870911) (QTree.L 0)) (QTree.Q (QTree.L 317491) (QTree.L 109394671) (QTree.L 1552911223579) (QTree.L 0)) (QTree.Q (QTree.L 1967071) (QTree.L 509109371) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8798483) (QTree.L 2349413431) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 42331) (QTree.L 43201591) (QTree.L 44117894591) (QTree.L 0)) (QTree.Q (QTree.L 528991) (QTree.L 167695991) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 2824823) (QTree.L 709022887) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12343871) (QTree.L 3940415891) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1499) (QTree.L 16730143) (QTree.L 7675865671) (QTree.L 0)) (QTree.Q (QTree.L 102031) (QTree.L 63763591) (QTree.L 130687803247) (QTree.L 0)) (QTree.Q (QTree.L 1008331) (QTree.L 257748811) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4581331) (QTree.L 1191936131) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 8627) (QTree.L 24396191) (QTree.L 14896883387) (QTree.L 0)) (QTree.Q (QTree.L 199343) (QTree.L 89816611) (QTree.L 421868617171) (QTree.L 0)) (QTree.Q (QTree.L 1452991) (QTree.L 390199811) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6463231) (QTree.L 1729991231) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 22067) (QTree.L 34574567) (QTree.L 28321742723) (QTree.L 0)) (QTree.Q (QTree.L 365471) (QTree.L 120712327) (QTree.L 2660828660491) (QTree.L 0)) (QTree.Q (QTree.L 2157539) (QTree.L 543721291) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9632507) (QTree.L 2744111371) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 51239) (QTree.L 46631131) (QTree.L 51537215731) (QTree.L 0)) (QTree.Q (QTree.L 591791) (QTree.L 184238419) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3131311) (QTree.L 781052999) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 13060867) (QTree.L 4555280731) (QTree.L 0) (QTree.L 0))))

private def qt_1_2 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 71) (QTree.L 14457719) (QTree.L 5620628911) (QTree.L 0)) (QTree.Q (QTree.L 63803) (QTree.L 49407359) (QTree.L 63853059271) (QTree.L 0)) (QTree.Q (QTree.L 663587) (QTree.L 204548891) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3512983) (QTree.L 930125659) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 2887) (QTree.L 18919811) (QTree.L 9416926111) (QTree.L 0)) (QTree.Q (QTree.L 123007) (QTree.L 71437367) (QTree.L 197261657539) (QTree.L 0)) (QTree.Q (QTree.L 1140803) (QTree.L 291810247) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5001979) (QTree.L 1368382471) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 11471) (QTree.L 26952311) (QTree.L 17132277163) (QTree.L 0)) (QTree.Q (QTree.L 236699) (QTree.L 96165499) (QTree.L 619121513011) (QTree.L 0)) (QTree.Q (QTree.L 1669571) (QTree.L 426257287) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7319659) (QTree.L 1985572291) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 29387) (QTree.L 37250071) (QTree.L 35470853419) (QTree.L 0)) (QTree.Q (QTree.L 421279) (QTree.L 140508611) (QTree.L 7617952231891) (QTree.L 0)) (QTree.Q (QTree.L 2380379) (QTree.L 604148359) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10595047) (QTree.L 3109992887) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 383) (QTree.L 15276647) (QTree.L 6234431659) (QTree.L 0)) (QTree.Q (QTree.L 75571) (QTree.L 55435199) (QTree.L 79310670011) (QTree.L 0)) (QTree.Q (QTree.L 782231) (QTree.L 223277627) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3943967) (QTree.L 1023939071) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 4523) (QTree.L 20559787) (QTree.L 10839083179) (QTree.L 0)) (QTree.Q (QTree.L 149731) (QTree.L 77202511) (QTree.L 260056903471) (QTree.L 0)) (QTree.Q (QTree.L 1247291) (QTree.L 319165991) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5442347) (QTree.L 1477586111) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 14939) (QTree.L 28556023) (QTree.L 21892683539) (QTree.L 0)) (QTree.Q (QTree.L 278279) (QTree.L 105260191) (QTree.L 905561000891) (QTree.L 0)) (QTree.Q (QTree.L 1865839) (QTree.L 467226607) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8036887) (QTree.L 2227909399) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 35527) (QTree.L 39729787) (QTree.L 39344402371) (QTree.L 0)) (QTree.Q (QTree.L 470867) (QTree.L 151188311) (QTree.L 25613515497571) (QTree.L 0)) (QTree.Q (QTree.L 2589203) (QTree.L 666088879) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11437427) (QTree.L 3571056347) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 839) (QTree.L 16094711) (QTree.L 7165939111) (QTree.L 0)) (QTree.Q (QTree.L 89231) (QTree.L 60138079) (QTree.L 108516428203) (QTree.L 0)) (QTree.Q (QTree.L 889043) (QTree.L 243686059) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4338491) (QTree.L 1120367491) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 6287) (QTree.L 22924331) (QTree.L 12926119831) (QTree.L 0)) (QTree.Q (QTree.L 179999) (QTree.L 84305167) (QTree.L 332758556131) (QTree.L 0)) (QTree.Q (QTree.L 1363027) (QTree.L 350380031) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5891939) (QTree.L 1612220611) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 18583) (QTree.L 32471531) (QTree.L 25324227787) (QTree.L 0)) (QTree.Q (QTree.L 322631) (QTree.L 112401043) (QTree.L 1631891894179) (QTree.L 0)) (QTree.Q (QTree.L 2039423) (QTree.L 524108131) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8903819) (QTree.L 2440946531) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 45319) (QTree.L 43764631) (QTree.L 44916386971) (QTree.L 0)) (QTree.Q (QTree.L 535991) (QTree.L 171350323) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 2901911) (QTree.L 731769611) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12460163) (QTree.L 4132814071) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1787) (QTree.L 17044483) (QTree.L 8035388791) (QTree.L 0)) (QTree.Q (QTree.L 108187) (QTree.L 64294231) (QTree.L 142983315931) (QTree.L 0)) (QTree.Q (QTree.L 1036831) (QTree.L 265323031) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4638791) (QTree.L 1251712211) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 8971) (QTree.L 24597743) (QTree.L 15264459211) (QTree.L 0)) (QTree.Q (QTree.L 210019) (QTree.L 90900371) (QTree.L 459746354299) (QTree.L 0)) (QTree.Q (QTree.L 1520923) (QTree.L 397687291) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6580991) (QTree.L 1766256311) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 23371) (QTree.L 35360711) (QTree.L 30282255823) (QTree.L 0)) (QTree.Q (QTree.L 373199) (QTree.L 122568811) (QTree.L 3329304136159) (QTree.L 0)) (QTree.Q (QTree.L 2249171) (QTree.L 549187211) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9832271) (QTree.L 2816219407) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 52027) (QTree.L 47093971) (QTree.L 54340683431) (QTree.L 0)) (QTree.Q (QTree.L 606971) (QTree.L 190111531) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3199571) (QTree.L 814949939) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 13357343) (QTree.L 4652500399) (QTree.L 0) (QTree.L 0))))

private def qt_1_3 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 107) (QTree.L 14726027) (QTree.L 5687251571) (QTree.L 0)) (QTree.Q (QTree.L 66947) (QTree.L 51874447) (QTree.L 65854666879) (QTree.L 0)) (QTree.Q (QTree.L 690119) (QTree.L 209572091) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3599779) (QTree.L 941005591) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 3163) (QTree.L 19432327) (QTree.L 9951219791) (QTree.L 0)) (QTree.Q (QTree.L 130211) (QTree.L 72374611) (QTree.L 210126086171) (QTree.L 0)) (QTree.Q (QTree.L 1168987) (QTree.L 297364783) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5063111) (QTree.L 1394914907) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 12503) (QTree.L 27165623) (QTree.L 17683828163) (QTree.L 0)) (QTree.Q (QTree.L 257687) (QTree.L 98693323) (QTree.L 706590034459) (QTree.L 0)) (QTree.Q (QTree.L 1709203) (QTree.L 435562271) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7470079) (QTree.L 2024648627) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 30211) (QTree.L 38340611) (QTree.L 36248855371) (QTree.L 0)) (QTree.Q (QTree.L 428231) (QTree.L 142939343) (QTree.L 10133696162591) (QTree.L 0)) (QTree.Q (QTree.L 2446879) (QTree.L 614363443) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10700383) (QTree.L 3188413411) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 443) (QTree.L 15397411) (QTree.L 6664392463) (QTree.L 0)) (QTree.Q (QTree.L 81283) (QTree.L 56027479) (QTree.L 90780011323) (QTree.L 0)) (QTree.Q (QTree.L 803591) (QTree.L 231941711) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4088839) (QTree.L 1071560491) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 4931) (QTree.L 20920847) (QTree.L 11323801831) (QTree.L 0)) (QTree.Q (QTree.L 158731) (QTree.L 78820171) (QTree.L 272008406671) (QTree.L 0)) (QTree.Q (QTree.L 1299211) (QTree.L 330336623) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5521363) (QTree.L 1494703211) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 16567) (QTree.L 29298127) (QTree.L 22978565611) (QTree.L 0)) (QTree.Q (QTree.L 288839) (QTree.L 105935831) (QTree.L 1116669051499) (QTree.L 0)) (QTree.Q (QTree.L 1907231) (QTree.L 480598847) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8192003) (QTree.L 2235657271) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 38039) (QTree.L 40752911) (QTree.L 41263641511) (QTree.L 0)) (QTree.Q (QTree.L 493711) (QTree.L 152835047) (QTree.L 32691359891191) (QTree.L 0)) (QTree.Q (QTree.L 2629867) (QTree.L 670770871) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11658011) (QTree.L 3646554367) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1031) (QTree.L 16309411) (QTree.L 7413324811) (QTree.L 0)) (QTree.Q (QTree.L 90403) (QTree.L 61050991) (QTree.L 119662141171) (QTree.L 0)) (QTree.Q (QTree.L 910471) (QTree.L 250134431) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4441999) (QTree.L 1139509471) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 6971) (QTree.L 23393371) (QTree.L 13392651647) (QTree.L 0)) (QTree.Q (QTree.L 189463) (QTree.L 85112743) (QTree.L 357520873711) (QTree.L 0)) (QTree.Q (QTree.L 1389623) (QTree.L 363121123) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6165979) (QTree.L 1663820159) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 19471) (QTree.L 33471439) (QTree.L 26254207211) (QTree.L 0)) (QTree.Q (QTree.L 340919) (QTree.L 114456343) (QTree.L 1821933715603) (QTree.L 0)) (QTree.Q (QTree.L 2056891) (QTree.L 526106923) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9045191) (QTree.L 2585328019) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 46411) (QTree.L 45278923) (QTree.L 46716249119) (QTree.L 0)) (QTree.Q (QTree.L 549011) (QTree.L 177619027) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 2932271) (QTree.L 741353159) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12587303) (QTree.L 4294376087) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 2003) (QTree.L 17251811) (QTree.L 8237859631) (QTree.L 0)) (QTree.Q (QTree.L 111827) (QTree.L 66919711) (QTree.L 152672387011) (QTree.L 0)) (QTree.Q (QTree.L 1069811) (QTree.L 268855511) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4744111) (QTree.L 1259830391) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 9431) (QTree.L 25555531) (QTree.L 15651726091) (QTree.L 0)) (QTree.Q (QTree.L 222779) (QTree.L 91707487) (QTree.L 486339428191) (QTree.L 0)) (QTree.Q (QTree.L 1544159) (QTree.L 403784239) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6798391) (QTree.L 1815605611) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 24179) (QTree.L 35713159) (QTree.L 31393268791) (QTree.L 0)) (QTree.Q (QTree.L 377287) (QTree.L 124851091) (QTree.L 3890873508523) (QTree.L 0)) (QTree.Q (QTree.L 2275859) (QTree.L 558055499) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10011607) (QTree.L 2881460011) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 53087) (QTree.L 47763871) (QTree.L 55414328971) (QTree.L 0)) (QTree.Q (QTree.L 614483) (QTree.L 191742491) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3263287) (QTree.L 833005031) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 13673731) (QTree.L 4800433639) (QTree.L 0) (QTree.L 0))))

private def qt_2_0 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 11) (QTree.L 13937587) (QTree.L 5153053907) (QTree.L 0)) (QTree.Q (QTree.L 59467) (QTree.L 48362791) (QTree.L 57636930731) (QTree.L 0)) (QTree.Q (QTree.L 627947) (QTree.L 199269071) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3309307) (QTree.L 873404071) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 2339) (QTree.L 18269131) (QTree.L 8587047379) (QTree.L 0)) (QTree.Q (QTree.L 114479) (QTree.L 68153647) (QTree.L 173335084231) (QTree.L 0)) (QTree.Q (QTree.L 1113971) (QTree.L 277385291) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4839187) (QTree.L 1312243703) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 10627) (QTree.L 26193091) (QTree.L 16843608263) (QTree.L 0)) (QTree.Q (QTree.L 226367) (QTree.L 93569719) (QTree.L 531921299911) (QTree.L 0)) (QTree.Q (QTree.L 1616231) (QTree.L 411870031) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7005571) (QTree.L 1859255831) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 27611) (QTree.L 36347039) (QTree.L 32978148191) (QTree.L 0)) (QTree.Q (QTree.L 389299) (QTree.L 133920931) (QTree.L 6256193353411) (QTree.L 0)) (QTree.Q (QTree.L 2335139) (QTree.L 568097531) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10276631) (QTree.L 2961691279) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 191) (QTree.L 14785079) (QTree.L 6022096627) (QTree.L 0)) (QTree.Q (QTree.L 70123) (QTree.L 53232271) (QTree.L 72826254931) (QTree.L 0)) (QTree.Q (QTree.L 726331) (QTree.L 213182971) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3760639) (QTree.L 955256011) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 3391) (QTree.L 19902683) (QTree.L 10429829411) (QTree.L 0)) (QTree.Q (QTree.L 138731) (QTree.L 73645027) (QTree.L 222439816327) (QTree.L 0)) (QTree.Q (QTree.L 1195679) (QTree.L 305981131) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5178031) (QTree.L 1434722719) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 13567) (QTree.L 27999511) (QTree.L 18516708211) (QTree.L 0)) (QTree.Q (QTree.L 266047) (QTree.L 100514371) (QTree.L 727748064187) (QTree.L 0)) (QTree.Q (QTree.L 1807571) (QTree.L 442227091) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7730531) (QTree.L 2074511011) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 31799) (QTree.L 38948339) (QTree.L 36856759171) (QTree.L 0)) (QTree.Q (QTree.L 439891) (QTree.L 144672347) (QTree.L 14969105672431) (QTree.L 0)) (QTree.Q (QTree.L 2497811) (QTree.L 637365191) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11036299) (QTree.L 3377031811) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 571) (QTree.L 15650779) (QTree.L 6749279447) (QTree.L 0)) (QTree.Q (QTree.L 84011) (QTree.L 57504371) (QTree.L 96883944431) (QTree.L 0)) (QTree.Q (QTree.L 843779) (QTree.L 237166931) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4174171) (QTree.L 1092583031) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 5659) (QTree.L 21675239) (QTree.L 11817045571) (QTree.L 0)) (QTree.Q (QTree.L 162691) (QTree.L 81884923) (QTree.L 297382795711) (QTree.L 0)) (QTree.Q (QTree.L 1318283) (QTree.L 337499471) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5660899) (QTree.L 1542639671) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 17539) (QTree.L 30998311) (QTree.L 24038873431) (QTree.L 0)) (QTree.Q (QTree.L 308491) (QTree.L 107439491) (QTree.L 1218731299787) (QTree.L 0)) (QTree.Q (QTree.L 1939939) (QTree.L 495894491) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8729059) (QTree.L 2303747759) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 40471) (QTree.L 42709759) (QTree.L 42935236891) (QTree.L 0)) (QTree.Q (QTree.L 524591) (QTree.L 166732567) (QTree.L 107481013629991) (QTree.L 0)) (QTree.Q (QTree.L 2748731) (QTree.L 692832911) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11894191) (QTree.L 3844679983) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1327) (QTree.L 16500247) (QTree.L 7610341891) (QTree.L 0)) (QTree.Q (QTree.L 99679) (QTree.L 63179923) (QTree.L 126706126691) (QTree.L 0)) (QTree.Q (QTree.L 967139) (QTree.L 254184547) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4537391) (QTree.L 1179205171) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 7487) (QTree.L 23956843) (QTree.L 14110579939) (QTree.L 0)) (QTree.Q (QTree.L 196727) (QTree.L 86726147) (QTree.L 397188421631) (QTree.L 0)) (QTree.Q (QTree.L 1426063) (QTree.L 381077111) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6327707) (QTree.L 1712801399) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 21319) (QTree.L 33785291) (QTree.L 28063775543) (QTree.L 0)) (QTree.Q (QTree.L 356831) (QTree.L 118228111) (QTree.L 2301386004611) (QTree.L 0)) (QTree.Q (QTree.L 2125579) (QTree.L 533472343) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9532811) (QTree.L 2692737191) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 48299) (QTree.L 46221187) (QTree.L 50595114571) (QTree.L 0)) (QTree.Q (QTree.L 572867) (QTree.L 181348883) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3087167) (QTree.L 771610027) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12870259) (QTree.L 4374744947) (QTree.L 0) (QTree.L 0))))

private def qt_2_1 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 47) (QTree.L 14368979) (QTree.L 5347906411) (QTree.L 0)) (QTree.Q (QTree.L 62459) (QTree.L 48913411) (QTree.L 59698607431) (QTree.L 0)) (QTree.Q (QTree.L 646991) (QTree.L 200360131) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3419963) (QTree.L 911056147) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 2699) (QTree.L 18665791) (QTree.L 8720021311) (QTree.L 0)) (QTree.Q (QTree.L 118691) (QTree.L 70233767) (QTree.L 187893511807) (QTree.L 0)) (QTree.Q (QTree.L 1137811) (QTree.L 285270371) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4920631) (QTree.L 1340497159) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 11243) (QTree.L 26795231) (QTree.L 17059168127) (QTree.L 0)) (QTree.Q (QTree.L 231611) (QTree.L 95489239) (QTree.L 552207345691) (QTree.L 0)) (QTree.Q (QTree.L 1645927) (QTree.L 420705031) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7162247) (QTree.L 1948017523) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 28843) (QTree.L 37025171) (QTree.L 34701081871) (QTree.L 0)) (QTree.Q (QTree.L 403547) (QTree.L 138449191) (QTree.L 7165400908667) (QTree.L 0)) (QTree.Q (QTree.L 2348347) (QTree.L 598351027) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10380371) (QTree.L 3048935891) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 311) (QTree.L 15214291) (QTree.L 6201981787) (QTree.L 0)) (QTree.Q (QTree.L 72727) (QTree.L 54540223) (QTree.L 74841288611) (QTree.L 0)) (QTree.Q (QTree.L 756467) (QTree.L 216918131) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3830611) (QTree.L 999423371) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 4003) (QTree.L 20119331) (QTree.L 10563815131) (QTree.L 0)) (QTree.Q (QTree.L 144899) (QTree.L 74966431) (QTree.L 245936166631) (QTree.L 0)) (QTree.Q (QTree.L 1231231) (QTree.L 315386891) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5341571) (QTree.L 1462190731) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 14431) (QTree.L 28318291) (QTree.L 20262312071) (QTree.L 0)) (QTree.Q (QTree.L 269179) (QTree.L 103540711) (QTree.L 828151688911) (QTree.L 0)) (QTree.Q (QTree.L 1831831) (QTree.L 456258683) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7906471) (QTree.L 2103421867) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 33023) (QTree.L 39544891) (QTree.L 38972936731) (QTree.L 0)) (QTree.Q (QTree.L 459383) (QTree.L 147944603) (QTree.L 18117297608411) (QTree.L 0)) (QTree.Q (QTree.L 2572747) (QTree.L 662549603) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11238307) (QTree.L 3518605091) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 683) (QTree.L 15956711) (QTree.L 6995963591) (QTree.L 0)) (QTree.Q (QTree.L 87011) (QTree.L 58911971) (QTree.L 102808318471) (QTree.L 0)) (QTree.Q (QTree.L 870367) (QTree.L 240264571) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4313191) (QTree.L 1104078431) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 6043) (QTree.L 22457579) (QTree.L 12260747311) (QTree.L 0)) (QTree.Q (QTree.L 170347) (QTree.L 83397679) (QTree.L 322640788471) (QTree.L 0)) (QTree.Q (QTree.L 1358611) (QTree.L 341248931) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5803019) (QTree.L 1579557211) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 18191) (QTree.L 31586171) (QTree.L 24818522191) (QTree.L 0)) (QTree.Q (QTree.L 319639) (QTree.L 109429171) (QTree.L 1556731423391) (QTree.L 0)) (QTree.Q (QTree.L 1993531) (QTree.L 511701191) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8860567) (QTree.L 2351112479) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 42683) (QTree.L 43311071) (QTree.L 44442688907) (QTree.L 0)) (QTree.Q (QTree.L 530063) (QTree.L 168887759) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 2831011) (QTree.L 714403691) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12347611) (QTree.L 3956963011) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1559) (QTree.L 16757203) (QTree.L 7712546843) (QTree.L 0)) (QTree.Q (QTree.L 102103) (QTree.L 64021387) (QTree.L 131617438591) (QTree.L 0)) (QTree.Q (QTree.L 1012691) (QTree.L 259462127) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4603171) (QTree.L 1192138091) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 8779) (QTree.L 24425831) (QTree.L 14941934591) (QTree.L 0)) (QTree.Q (QTree.L 199811) (QTree.L 90300211) (QTree.L 436057323703) (QTree.L 0)) (QTree.Q (QTree.L 1490171) (QTree.L 391582591) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6477307) (QTree.L 1738215571) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 22079) (QTree.L 34597291) (QTree.L 29183724571) (QTree.L 0)) (QTree.Q (QTree.L 367819) (QTree.L 122347811) (QTree.L 2967001315279) (QTree.L 0)) (QTree.Q (QTree.L 2175083) (QTree.L 545205571) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9648011) (QTree.L 2800875463) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 51563) (QTree.L 46772111) (QTree.L 52573053391) (QTree.L 0)) (QTree.Q (QTree.L 593447) (QTree.L 187142971) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3136603) (QTree.L 786921671) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 13123111) (QTree.L 4569503611) (QTree.L 0) (QTree.L 0))))

private def qt_2_2 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 79) (QTree.L 14556319) (QTree.L 5621450011) (QTree.L 0)) (QTree.Q (QTree.L 64091) (QTree.L 50405191) (QTree.L 64016405311) (QTree.L 0)) (QTree.Q (QTree.L 665419) (QTree.L 205028671) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3531683) (QTree.L 930727799) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 2903) (QTree.L 19111639) (QTree.L 9478879411) (QTree.L 0)) (QTree.Q (QTree.L 123311) (QTree.L 71672371) (QTree.L 198207874411) (QTree.L 0)) (QTree.Q (QTree.L 1151243) (QTree.L 293566711) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5017559) (QTree.L 1368949583) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 11731) (QTree.L 26996971) (QTree.L 17158751611) (QTree.L 0)) (QTree.Q (QTree.L 246611) (QTree.L 98053187) (QTree.L 684125308231) (QTree.L 0)) (QTree.Q (QTree.L 1671671) (QTree.L 426693983) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7396663) (QTree.L 1988520431) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 29947) (QTree.L 37807771) (QTree.L 35597316431) (QTree.L 0)) (QTree.Q (QTree.L 422111) (QTree.L 140720119) (QTree.L 7902083311123) (QTree.L 0)) (QTree.Q (QTree.L 2381191) (QTree.L 607560383) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10649311) (QTree.L 3129674263) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 419) (QTree.L 15294311) (QTree.L 6249943411) (QTree.L 0)) (QTree.Q (QTree.L 76039) (QTree.L 55656511) (QTree.L 80065650211) (QTree.L 0)) (QTree.Q (QTree.L 782783) (QTree.L 223374299) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3950291) (QTree.L 1029567631) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 4703) (QTree.L 20656991) (QTree.L 10898805347) (QTree.L 0)) (QTree.Q (QTree.L 154571) (QTree.L 77267191) (QTree.L 260156678783) (QTree.L 0)) (QTree.Q (QTree.L 1250771) (QTree.L 321007091) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5449391) (QTree.L 1483974031) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 15107) (QTree.L 28717019) (QTree.L 22359904711) (QTree.L 0)) (QTree.Q (QTree.L 278807) (QTree.L 105417511) (QTree.L 956960052907) (QTree.L 0)) (QTree.Q (QTree.L 1876631) (QTree.L 473176471) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8080271) (QTree.L 2229053971) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 35531) (QTree.L 39893731) (QTree.L 39933623731) (QTree.L 0)) (QTree.Q (QTree.L 474307) (QTree.L 151336483) (QTree.L 27877908128071) (QTree.L 0)) (QTree.Q (QTree.L 2593691) (QTree.L 668137471) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11521483) (QTree.L 3575808391) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 859) (QTree.L 16104271) (QTree.L 7265691031) (QTree.L 0)) (QTree.Q (QTree.L 89431) (QTree.L 60834467) (QTree.L 110109176087) (QTree.L 0)) (QTree.Q (QTree.L 896323) (QTree.L 244197691) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4370939) (QTree.L 1123094831) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 6491) (QTree.L 23025311) (QTree.L 13105276031) (QTree.L 0)) (QTree.Q (QTree.L 186187) (QTree.L 84703711) (QTree.L 343834787479) (QTree.L 0)) (QTree.Q (QTree.L 1365911) (QTree.L 358888531) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5915911) (QTree.L 1641446291) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 18787) (QTree.L 32613923) (QTree.L 25337828671) (QTree.L 0)) (QTree.Q (QTree.L 328043) (QTree.L 112858747) (QTree.L 1653554055847) (QTree.L 0)) (QTree.Q (QTree.L 2040107) (QTree.L 525163003) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8961959) (QTree.L 2483884859) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 45943) (QTree.L 44154067) (QTree.L 45403176911) (QTree.L 0)) (QTree.Q (QTree.L 538799) (QTree.L 173645447) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 2916691) (QTree.L 734057743) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12530263) (QTree.L 4199625431) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1847) (QTree.L 17044711) (QTree.L 8054525711) (QTree.L 0)) (QTree.Q (QTree.L 108263) (QTree.L 64365731) (QTree.L 149371612391) (QTree.L 0)) (QTree.Q (QTree.L 1045799) (QTree.L 266432783) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4640143) (QTree.L 1253647627) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 9007) (QTree.L 24654631) (QTree.L 15372729191) (QTree.L 0)) (QTree.Q (QTree.L 213599) (QTree.L 91188791) (QTree.L 463112404483) (QTree.L 0)) (QTree.Q (QTree.L 1527791) (QTree.L 398883343) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6588011) (QTree.L 1782635471) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 23431) (QTree.L 35384119) (QTree.L 30454133711) (QTree.L 0)) (QTree.Q (QTree.L 375667) (QTree.L 123633511) (QTree.L 3482459419531) (QTree.L 0)) (QTree.Q (QTree.L 2249183) (QTree.L 551741191) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9855187) (QTree.L 2819082631) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 52259) (QTree.L 47357311) (QTree.L 54568516003) (QTree.L 0)) (QTree.Q (QTree.L 609179) (QTree.L 190982111) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3206711) (QTree.L 821425291) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 13414259) (QTree.L 4703526647) (QTree.L 0) (QTree.L 0))))

private def qt_2_3 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 131) (QTree.L 14738263) (QTree.L 5745811471) (QTree.L 0)) (QTree.Q (QTree.L 67679) (QTree.L 51953791) (QTree.L 69270744731) (QTree.L 0)) (QTree.Q (QTree.L 697111) (QTree.L 209689663) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3650791) (QTree.L 942571631) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 3191) (QTree.L 19463791) (QTree.L 10022477011) (QTree.L 0)) (QTree.Q (QTree.L 133631) (QTree.L 72582511) (QTree.L 215730805291) (QTree.L 0)) (QTree.Q (QTree.L 1173631) (QTree.L 298993423) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5078191) (QTree.L 1397014711) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 12923) (QTree.L 27291031) (QTree.L 17832051571) (QTree.L 0)) (QTree.Q (QTree.L 258611) (QTree.L 98828311) (QTree.L 708647065127) (QTree.L 0)) (QTree.Q (QTree.L 1721183) (QTree.L 436187599) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7516211) (QTree.L 2056127459) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 30319) (QTree.L 38396983) (QTree.L 36306997819) (QTree.L 0)) (QTree.Q (QTree.L 430883) (QTree.L 143376091) (QTree.L 10870378565047) (QTree.L 0)) (QTree.Q (QTree.L 2448443) (QTree.L 616036279) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10804067) (QTree.L 3200098903) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 463) (QTree.L 15564011) (QTree.L 6691115887) (QTree.L 0)) (QTree.Q (QTree.L 81839) (QTree.L 56258203) (QTree.L 90947526671) (QTree.L 0)) (QTree.Q (QTree.L 809507) (QTree.L 233976679) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4094791) (QTree.L 1071691391) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 5039) (QTree.L 21052039) (QTree.L 11461422883) (QTree.L 0)) (QTree.Q (QTree.L 158747) (QTree.L 79197511) (QTree.L 272842580011) (QTree.L 0)) (QTree.Q (QTree.L 1301939) (QTree.L 332923207) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5533067) (QTree.L 1501999591) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 16927) (QTree.L 30323203) (QTree.L 23092080731) (QTree.L 0)) (QTree.Q (QTree.L 292147) (QTree.L 106082131) (QTree.L 1127288272111) (QTree.L 0)) (QTree.Q (QTree.L 1913003) (QTree.L 481716691) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8215411) (QTree.L 2246334091) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 38767) (QTree.L 41416931) (QTree.L 41420909531) (QTree.L 0)) (QTree.Q (QTree.L 496211) (QTree.L 155534191) (QTree.L 34616740596439) (QTree.L 0)) (QTree.Q (QTree.L 2654719) (QTree.L 684765511) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11662171) (QTree.L 3786112331) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1103) (QTree.L 16340039) (QTree.L 7448302291) (QTree.L 0)) (QTree.Q (QTree.L 91183) (QTree.L 61641763) (QTree.L 122323271071) (QTree.L 0)) (QTree.Q (QTree.L 922531) (QTree.L 251145511) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4460699) (QTree.L 1145352391) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 7027) (QTree.L 23415107) (QTree.L 13608665071) (QTree.L 0)) (QTree.Q (QTree.L 190763) (QTree.L 85255171) (QTree.L 358351351931) (QTree.L 0)) (QTree.Q (QTree.L 1402127) (QTree.L 366349831) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6202043) (QTree.L 1685209219) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 20011) (QTree.L 33504791) (QTree.L 26714570611) (QTree.L 0)) (QTree.Q (QTree.L 352411) (QTree.L 114875671) (QTree.L 1841509954831) (QTree.L 0)) (QTree.Q (QTree.L 2094979) (QTree.L 527222147) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9102787) (QTree.L 2623343339) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 46691) (QTree.L 45606271) (QTree.L 46771023391) (QTree.L 0)) (QTree.Q (QTree.L 554467) (QTree.L 179092519) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 2942759) (QTree.L 747870971) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12698347) (QTree.L 4295006431) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 2083) (QTree.L 17620807) (QTree.L 8261300587) (QTree.L 0)) (QTree.Q (QTree.L 112139) (QTree.L 67013491) (QTree.L 158915237911) (QTree.L 0)) (QTree.Q (QTree.L 1069927) (QTree.L 270336067) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4767311) (QTree.L 1270353527) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 9463) (QTree.L 25571911) (QTree.L 16115417683) (QTree.L 0)) (QTree.Q (QTree.L 223211) (QTree.L 92789503) (QTree.L 507576841591) (QTree.L 0)) (QTree.Q (QTree.L 1552643) (QTree.L 406816411) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6908971) (QTree.L 1818748231) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 25439) (QTree.L 35877931) (QTree.L 31916596531) (QTree.L 0)) (QTree.Q (QTree.L 383839) (QTree.L 126650239) (QTree.L 4078063299311) (QTree.L 0)) (QTree.Q (QTree.L 2284019) (QTree.L 558899311) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10068367) (QTree.L 2883090211) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 54367) (QTree.L 47793019) (QTree.L 55639361779) (QTree.L 0)) (QTree.Q (QTree.L 620311) (QTree.L 195255971) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3279607) (QTree.L 844713871) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 13734911) (QTree.L 4916378479) (QTree.L 0) (QTree.L 0))))

private def qt_3_0 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 23) (QTree.L 14031767) (QTree.L 5178407911) (QTree.L 0)) (QTree.Q (QTree.L 60611) (QTree.L 48427391) (QTree.L 57778361411) (QTree.L 0)) (QTree.Q (QTree.L 628811) (QTree.L 199273559) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3346927) (QTree.L 876205331) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 2347) (QTree.L 18622319) (QTree.L 8614515911) (QTree.L 0)) (QTree.Q (QTree.L 115571) (QTree.L 68196283) (QTree.L 181534989091) (QTree.L 0)) (QTree.Q (QTree.L 1120811) (QTree.L 277918891) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4871959) (QTree.L 1319903971) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 10739) (QTree.L 26378459) (QTree.L 16864065791) (QTree.L 0)) (QTree.Q (QTree.L 227011) (QTree.L 94175819) (QTree.L 532165732099) (QTree.L 0)) (QTree.Q (QTree.L 1621699) (QTree.L 412766971) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7017347) (QTree.L 1873542971) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 27691) (QTree.L 36369763) (QTree.L 34010630611) (QTree.L 0)) (QTree.Q (QTree.L 389663) (QTree.L 135496411) (QTree.L 6315244007983) (QTree.L 0)) (QTree.Q (QTree.L 2336111) (QTree.L 590136163) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10345171) (QTree.L 2997824831) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 211) (QTree.L 14791531) (QTree.L 6025684211) (QTree.L 0)) (QTree.Q (QTree.L 70379) (QTree.L 53373167) (QTree.L 73349383031) (QTree.L 0)) (QTree.Q (QTree.L 735263) (QTree.L 214312099) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3780971) (QTree.L 968341727) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 3539) (QTree.L 20030011) (QTree.L 10436690083) (QTree.L 0)) (QTree.Q (QTree.L 140071) (QTree.L 73816891) (QTree.L 230939919211) (QTree.L 0)) (QTree.Q (QTree.L 1206691) (QTree.L 310041887) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5258639) (QTree.L 1436129707) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 13759) (QTree.L 28210099) (QTree.L 19594400827) (QTree.L 0)) (QTree.Q (QTree.L 266663) (QTree.L 101610367) (QTree.L 731814728503) (QTree.L 0)) (QTree.Q (QTree.L 1810271) (QTree.L 444245803) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7845671) (QTree.L 2089412711) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 32063) (QTree.L 38994271) (QTree.L 37144182811) (QTree.L 0)) (QTree.Q (QTree.L 447331) (QTree.L 145309711) (QTree.L 16646520680791) (QTree.L 0)) (QTree.Q (QTree.L 2503183) (QTree.L 641952403) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11109671) (QTree.L 3378344971) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 599) (QTree.L 15697991) (QTree.L 6750113371) (QTree.L 0)) (QTree.Q (QTree.L 84631) (QTree.L 58020491) (QTree.L 99612923411) (QTree.L 0)) (QTree.Q (QTree.L 850403) (QTree.L 238277747) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4222219) (QTree.L 1097173507) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 5843) (QTree.L 21822907) (QTree.L 11821247671) (QTree.L 0)) (QTree.Q (QTree.L 164011) (QTree.L 82260179) (QTree.L 307309894711) (QTree.L 0)) (QTree.Q (QTree.L 1332319) (QTree.L 338151659) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5676403) (QTree.L 1558639391) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 17579) (QTree.L 31293571) (QTree.L 24163577131) (QTree.L 0)) (QTree.Q (QTree.L 310727) (QTree.L 107586779) (QTree.L 1320932883271) (QTree.L 0)) (QTree.Q (QTree.L 1955747) (QTree.L 500814731) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8731031) (QTree.L 2309995871) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 41231) (QTree.L 42820339) (QTree.L 42965923183) (QTree.L 0)) (QTree.Q (QTree.L 525199) (QTree.L 166955471) (QTree.L 164660162396731) (QTree.L 0)) (QTree.Q (QTree.L 2772331) (QTree.L 706215599) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11916763) (QTree.L 3853377727) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1427) (QTree.L 16535663) (QTree.L 7631260391) (QTree.L 0)) (QTree.Q (QTree.L 101347) (QTree.L 63394871) (QTree.L 128117236171) (QTree.L 0)) (QTree.Q (QTree.L 984539) (QTree.L 256019947) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4550731) (QTree.L 1181180911) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 7499) (QTree.L 24152071) (QTree.L 14362066447) (QTree.L 0)) (QTree.Q (QTree.L 198031) (QTree.L 88175023) (QTree.L 414372696739) (QTree.L 0)) (QTree.Q (QTree.L 1430279) (QTree.L 383054099) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6333419) (QTree.L 1715703991) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 21391) (QTree.L 34272239) (QTree.L 28075049003) (QTree.L 0)) (QTree.Q (QTree.L 357239) (QTree.L 119335547) (QTree.L 2363125775011) (QTree.L 0)) (QTree.Q (QTree.L 2136011) (QTree.L 536205671) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9558407) (QTree.L 2727801539) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 49391) (QTree.L 46483691) (QTree.L 50802577607) (QTree.L 0)) (QTree.Q (QTree.L 580471) (QTree.L 181502707) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3091111) (QTree.L 772154111) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12958999) (QTree.L 4453766591) (QTree.L 0) (QTree.L 0))))

private def qt_3_1 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 59) (QTree.L 14373943) (QTree.L 5365970611) (QTree.L 0)) (QTree.Q (QTree.L 62791) (QTree.L 48958859) (QTree.L 60230240071) (QTree.L 0)) (QTree.Q (QTree.L 651067) (QTree.L 200510003) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3485171) (QTree.L 912516991) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 2711) (QTree.L 18853511) (QTree.L 8966767811) (QTree.L 0)) (QTree.Q (QTree.L 119783) (QTree.L 70698811) (QTree.L 191242253203) (QTree.L 0)) (QTree.Q (QTree.L 1138831) (QTree.L 290591891) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4921127) (QTree.L 1348256911) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 11311) (QTree.L 26802959) (QTree.L 17061754711) (QTree.L 0)) (QTree.Q (QTree.L 233663) (QTree.L 95708471) (QTree.L 555839072647) (QTree.L 0)) (QTree.Q (QTree.L 1647031) (QTree.L 421977271) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7187363) (QTree.L 1952381443) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 29023) (QTree.L 37066019) (QTree.L 34716483803) (QTree.L 0)) (QTree.Q (QTree.L 407219) (QTree.L 139554871) (QTree.L 7525378390531) (QTree.L 0)) (QTree.Q (QTree.L 2354899) (QTree.L 599843947) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10420411) (QTree.L 3068260031) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 331) (QTree.L 15222923) (QTree.L 6205539887) (QTree.L 0)) (QTree.Q (QTree.L 72931) (QTree.L 54765283) (QTree.L 76516670231) (QTree.L 0)) (QTree.Q (QTree.L 777479) (QTree.L 220995139) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3854159) (QTree.L 1020170383) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 4219) (QTree.L 20292119) (QTree.L 10742729999) (QTree.L 0)) (QTree.Q (QTree.L 145267) (QTree.L 76251631) (QTree.L 246828599291) (QTree.L 0)) (QTree.Q (QTree.L 1235807) (QTree.L 317406211) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5352647) (QTree.L 1462919327) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 14479) (QTree.L 28410199) (QTree.L 21067975391) (QTree.L 0)) (QTree.Q (QTree.L 275159) (QTree.L 103599211) (QTree.L 838239997211) (QTree.L 0)) (QTree.Q (QTree.L 1836979) (QTree.L 456506807) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7965079) (QTree.L 2156564411) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 33287) (QTree.L 39647947) (QTree.L 39126240011) (QTree.L 0)) (QTree.Q (QTree.L 461891) (QTree.L 148400831) (QTree.L 18168014054191) (QTree.L 0)) (QTree.Q (QTree.L 2574727) (QTree.L 663870299) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11401699) (QTree.L 3550036799) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 691) (QTree.L 15984511) (QTree.L 7026891691) (QTree.L 0)) (QTree.Q (QTree.L 87991) (QTree.L 59121547) (QTree.L 103823172311) (QTree.L 0)) (QTree.Q (QTree.L 870871) (QTree.L 242301643) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4318511) (QTree.L 1106311823) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 6091) (QTree.L 22671331) (QTree.L 12647064431) (QTree.L 0)) (QTree.Q (QTree.L 175523) (QTree.L 83815271) (QTree.L 328769429231) (QTree.L 0)) (QTree.Q (QTree.L 1360591) (QTree.L 342006919) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5844931) (QTree.L 1608617011) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 18371) (QTree.L 31829747) (QTree.L 24852545719) (QTree.L 0)) (QTree.Q (QTree.L 319931) (QTree.L 110224511) (QTree.L 1583736284131) (QTree.L 0)) (QTree.Q (QTree.L 2004083) (QTree.L 515629687) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8873723) (QTree.L 2381597219) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 42979) (QTree.L 43465907) (QTree.L 44520020887) (QTree.L 0)) (QTree.Q (QTree.L 531623) (QTree.L 168959363) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 2886907) (QTree.L 716245531) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12380971) (QTree.L 4066959131) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1571) (QTree.L 16848191) (QTree.L 7754167331) (QTree.L 0)) (QTree.Q (QTree.L 105691) (QTree.L 64077311) (QTree.L 132141861391) (QTree.L 0)) (QTree.Q (QTree.L 1014287) (QTree.L 259823411) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4618483) (QTree.L 1208036831) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 8807) (QTree.L 24551231) (QTree.L 15192947771) (QTree.L 0)) (QTree.Q (QTree.L 208319) (QTree.L 90354083) (QTree.L 447390441499) (QTree.L 0)) (QTree.Q (QTree.L 1493207) (QTree.L 395923711) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6506963) (QTree.L 1744004263) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 22679) (QTree.L 34998071) (QTree.L 29933939491) (QTree.L 0)) (QTree.Q (QTree.L 369071) (QTree.L 122444323) (QTree.L 3015022540531) (QTree.L 0)) (QTree.Q (QTree.L 2213843) (QTree.L 546296323) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9656827) (QTree.L 2800976543) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 51871) (QTree.L 46800491) (QTree.L 53278633591) (QTree.L 0)) (QTree.Q (QTree.L 598967) (QTree.L 188266783) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3152059) (QTree.L 799628831) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 13286131) (QTree.L 4612365031) (QTree.L 0) (QTree.L 0))))

private def qt_3_2 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 83) (QTree.L 14655499) (QTree.L 5647509011) (QTree.L 0)) (QTree.Q (QTree.L 64231) (QTree.L 51259183) (QTree.L 64265619419) (QTree.L 0)) (QTree.Q (QTree.L 685271) (QTree.L 206440963) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3543047) (QTree.L 937446511) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 2927) (QTree.L 19164883) (QTree.L 9697316903) (QTree.L 0)) (QTree.Q (QTree.L 128111) (QTree.L 71944783) (QTree.L 200560490131) (QTree.L 0)) (QTree.Q (QTree.L 1157899) (QTree.L 295332467) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5051531) (QTree.L 1387908391) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 12071) (QTree.L 27033163) (QTree.L 17379372011) (QTree.L 0)) (QTree.Q (QTree.L 251483) (QTree.L 98110871) (QTree.L 696491883907) (QTree.L 0)) (QTree.Q (QTree.L 1702823) (QTree.L 428274031) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7397347) (QTree.L 1999405871) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 30071) (QTree.L 38119511) (QTree.L 35791213331) (QTree.L 0)) (QTree.Q (QTree.L 424271) (QTree.L 140870263) (QTree.L 8145343776571) (QTree.L 0)) (QTree.Q (QTree.L 2387243) (QTree.L 608037431) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10683311) (QTree.L 3184824371) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 431) (QTree.L 15325591) (QTree.L 6298007431) (QTree.L 0)) (QTree.Q (QTree.L 78707) (QTree.L 55780843) (QTree.L 85187900491) (QTree.L 0)) (QTree.Q (QTree.L 791431) (QTree.L 224386163) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3967087) (QTree.L 1044224611) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 4831) (QTree.L 20661631) (QTree.L 10997139011) (QTree.L 0)) (QTree.Q (QTree.L 154883) (QTree.L 78613679) (QTree.L 268214996479) (QTree.L 0)) (QTree.Q (QTree.L 1272811) (QTree.L 323048111) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5450303) (QTree.L 1484388491) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 15439) (QTree.L 28787903) (QTree.L 22893781171) (QTree.L 0)) (QTree.Q (QTree.L 281291) (QTree.L 105772811) (QTree.L 1066854129727) (QTree.L 0)) (QTree.Q (QTree.L 1878911) (QTree.L 478101599) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8081971) (QTree.L 2232399643) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 36479) (QTree.L 40510471) (QTree.L 40935825547) (QTree.L 0)) (QTree.Q (QTree.L 487831) (QTree.L 151741591) (QTree.L 30401088487771) (QTree.L 0)) (QTree.Q (QTree.L 2598311) (QTree.L 668297983) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11532431) (QTree.L 3590861891) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 911) (QTree.L 16262291) (QTree.L 7352174831) (QTree.L 0)) (QTree.Q (QTree.L 89959) (QTree.L 60927491) (QTree.L 116554011883) (QTree.L 0)) (QTree.Q (QTree.L 903211) (QTree.L 244868443) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4395623) (QTree.L 1126905011) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 6883) (QTree.L 23166071) (QTree.L 13297585471) (QTree.L 0)) (QTree.Q (QTree.L 188791) (QTree.L 84728183) (QTree.L 349548282799) (QTree.L 0)) (QTree.Q (QTree.L 1371991) (QTree.L 362288011) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6024019) (QTree.L 1650887239) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 18911) (QTree.L 32639531) (QTree.L 25458142711) (QTree.L 0)) (QTree.Q (QTree.L 336227) (QTree.L 113861947) (QTree.L 1719173937391) (QTree.L 0)) (QTree.Q (QTree.L 2045023) (QTree.L 525345731) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8998991) (QTree.L 2520588071) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 46091) (QTree.L 44291699) (QTree.L 45910002139) (QTree.L 0)) (QTree.Q (QTree.L 542939) (QTree.L 174418063) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 2917643) (QTree.L 740382007) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12573859) (QTree.L 4240899391) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1871) (QTree.L 17160991) (QTree.L 8214765331) (QTree.L 0)) (QTree.Q (QTree.L 108571) (QTree.L 65934331) (QTree.L 151554759511) (QTree.L 0)) (QTree.Q (QTree.L 1056667) (QTree.L 266698147) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4686343) (QTree.L 1255824571) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 9011) (QTree.L 24869671) (QTree.L 15488503031) (QTree.L 0)) (QTree.Q (QTree.L 214891) (QTree.L 91225499) (QTree.L 465285773291) (QTree.L 0)) (QTree.Q (QTree.L 1528627) (QTree.L 402581191) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6624047) (QTree.L 1786454671) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 23623) (QTree.L 35547331) (QTree.L 30670286791) (QTree.L 0)) (QTree.Q (QTree.L 376531) (QTree.L 124138591) (QTree.L 3633602810839) (QTree.L 0)) (QTree.Q (QTree.L 2255111) (QTree.L 555704059) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9859543) (QTree.L 2827950511) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 52711) (QTree.L 47361491) (QTree.L 54755130431) (QTree.L 0)) (QTree.Q (QTree.L 612067) (QTree.L 191069971) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3209431) (QTree.L 829376791) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 13482463) (QTree.L 4719178411) (QTree.L 0) (QTree.L 0))))

private def qt_3_3 : QTree := QTree.Q (QTree.Q (QTree.Q (QTree.Q (QTree.L 139) (QTree.L 14750867) (QTree.L 5780965499) (QTree.L 0)) (QTree.Q (QTree.L 67759) (QTree.L 51999091) (QTree.L 69522783331) (QTree.L 0)) (QTree.Q (QTree.L 708527) (QTree.L 209725231) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3655103) (QTree.L 943109987) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 3299) (QTree.L 19482919) (QTree.L 10081650307) (QTree.L 0)) (QTree.Q (QTree.L 136943) (QTree.L 72592279) (QTree.L 216087753883) (QTree.L 0)) (QTree.Q (QTree.L 1176911) (QTree.L 300690391) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5104523) (QTree.L 1423267847) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 12959) (QTree.L 27659479) (QTree.L 17847766091) (QTree.L 0)) (QTree.Q (QTree.L 258971) (QTree.L 98976131) (QTree.L 719127164471) (QTree.L 0)) (QTree.Q (QTree.L 1735423) (QTree.L 437480891) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 7546991) (QTree.L 2063091031) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 30431) (QTree.L 38575967) (QTree.L 36411381007) (QTree.L 0)) (QTree.Q (QTree.L 434011) (QTree.L 143933323) (QTree.L 12234189897931) (QTree.L 0)) (QTree.Q (QTree.L 2459731) (QTree.L 619664519) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10826791) (QTree.L 3247653683) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 499) (QTree.L 15568411) (QTree.L 6702485791) (QTree.L 0)) (QTree.Q (QTree.L 83227) (QTree.L 56289971) (QTree.L 92340167011) (QTree.L 0)) (QTree.Q (QTree.L 819911) (QTree.L 234377131) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4122119) (QTree.L 1072515991) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 5107) (QTree.L 21242131) (QTree.L 11673886027) (QTree.L 0)) (QTree.Q (QTree.L 158863) (QTree.L 79724191) (QTree.L 274613594179) (QTree.L 0)) (QTree.Q (QTree.L 1311619) (QTree.L 334613891) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 5566991) (QTree.L 1507973611) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 16987) (QTree.L 30392363) (QTree.L 23174261111) (QTree.L 0)) (QTree.Q (QTree.L 298759) (QTree.L 106297819) (QTree.L 1161666957991) (QTree.L 0)) (QTree.Q (QTree.L 1924963) (QTree.L 489523399) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 8395531) (QTree.L 2289795223) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 39371) (QTree.L 42041011) (QTree.L 41608120331) (QTree.L 0)) (QTree.Q (QTree.L 504527) (QTree.L 160119499) (QTree.L 64227767994391) (QTree.L 0)) (QTree.Q (QTree.L 2661331) (QTree.L 685118911) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 11665831) (QTree.L 3792782111) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 1123) (QTree.L 16419859) (QTree.L 7555515871) (QTree.L 0)) (QTree.Q (QTree.L 91771) (QTree.L 62427199) (QTree.L 122552705731) (QTree.L 0)) (QTree.Q (QTree.L 930931) (QTree.L 251204207) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4474471) (QTree.L 1153640671) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 7243) (QTree.L 23498411) (QTree.L 13845939511) (QTree.L 0)) (QTree.Q (QTree.L 192271) (QTree.L 85397971) (QTree.L 359468273011) (QTree.L 0)) (QTree.Q (QTree.L 1408111) (QTree.L 367043431) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6232799) (QTree.L 1686041267) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 20707) (QTree.L 33517303) (QTree.L 26859029471) (QTree.L 0)) (QTree.Q (QTree.L 353123) (QTree.L 115721971) (QTree.L 1992234201959) (QTree.L 0)) (QTree.Q (QTree.L 2111539) (QTree.L 530896367) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 9292711) (QTree.L 2625815011) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 47059) (QTree.L 45618431) (QTree.L 47536936591) (QTree.L 0)) (QTree.Q (QTree.L 554611) (QTree.L 179597419) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 2996027) (QTree.L 754038979) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 12756031) (QTree.L 4302810331) (QTree.L 0) (QTree.L 0)))) (QTree.Q (QTree.Q (QTree.Q (QTree.L 2131) (QTree.L 17716711) (QTree.L 8402929627) (QTree.L 0)) (QTree.Q (QTree.L 112927) (QTree.L 67427543) (QTree.L 161644565111) (QTree.L 0)) (QTree.Q (QTree.L 1070491) (QTree.L 270813271) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 4815931) (QTree.L 1287371411) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 9619) (QTree.L 25617131) (QTree.L 16272258731) (QTree.L 0)) (QTree.Q (QTree.L 223823) (QTree.L 93383291) (QTree.L 509783784511) (QTree.L 0)) (QTree.Q (QTree.L 1563739) (QTree.L 409599191) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 6923047) (QTree.L 1826611931) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 25603) (QTree.L 36153391) (QTree.L 32501897611) (QTree.L 0)) (QTree.Q (QTree.L 385771) (QTree.L 126845863) (QTree.L 4623034562147) (QTree.L 0)) (QTree.Q (QTree.L 2300611) (QTree.L 559262159) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 10072943) (QTree.L 2942357111) (QTree.L 0) (QTree.L 0))) (QTree.Q (QTree.Q (QTree.L 55291) (QTree.L 47827903) (QTree.L 56247721531) (QTree.L 0)) (QTree.Q (QTree.L 624031) (QTree.L 195677791) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 3294259) (QTree.L 852329171) (QTree.L 0) (QTree.L 0)) (QTree.Q (QTree.L 13759747) (QTree.L 4960774183) (QTree.L 0) (QTree.L 0))))
private def qt_0 : QTree := QTree.Q qt_0_0 qt_0_1 qt_0_2 qt_0_3
private def qt_1 : QTree := QTree.Q qt_1_0 qt_1_1 qt_1_2 qt_1_3
private def qt_2 : QTree := QTree.Q qt_2_0 qt_2_1 qt_2_2 qt_2_3
private def qt_3 : QTree := QTree.Q qt_3_0 qt_3_1 qt_3_2 qt_3_3
private def primeTree : QTree := QTree.Q qt_0 qt_1 qt_2 qt_3

private def pchunk0 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (3,[2],2,[1]),
  (7,[3],3,[1]),
  (11,[5],2,[4]),
  (23,[11],5,[1]),
  (31,[3,5],3,[22,29]),
  (43,[7],3,[14]),
  (47,[23],5,[2]),
  (59,[29],2,[20]),
  (67,[11],2,[50]),
  (71,[5,7],7,[67,21]),
  (79,[13],3,[14]),
  (83,[41],2,[28]),
  (103,[17],5,[74]),
  (107,[53],2,[36]),
  (131,[13],2,[110]),
  (139,[23],2,[64]),
  (167,[83],5,[7]),
  (179,[89],2,[60]),
  (191,[19],19,[15]),
  (211,[5,7],2,[2,36]),
  (223,[37],3,[189]),
  (239,[17],7,[206]),
  (311,[31],17,[305]),
  (331,[5,11],3,[310,16]),
  (367,[61],6,[8]),
  (383,[191],5,[16]),
  (419,[11,19],2,[190,89]),
  (431,[43],7,[144]),
  (439,[73],15,[294]),
  (443,[13,17],2,[430,69]),
  (463,[7,11],3,[276,174]),
  (499,[83],7,[271]),
  (503,[251],5,[21]),
  (547,[7,13],2,[253,532]),
  (571,[5,19],3,[320,263]),
  (599,[13,23],7,[511,323]),
  (619,[103],2,[226]),
  (647,[17,19],5,[132,446]),
  (683,[31],5,[255]),
  (691,[5,23],3,[211,151]),
  (823,[137],3,[797]),
  (839,[419],11,[7]),
  (859,[11,13],2,[500,780]),
  (911,[7,13],17,[19,835]),
  (967,[7,23],5,[553,128]),
  (1031,[103],14,[404]),
  (1103,[19,29],5,[1016,1068]),
  (1123,[11,17],2,[1005,934]),
  (1259,[37],2,[481]),
  (1303,[7,31],6,[791,1085])
]

private def pchunk1 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (1327,[13,17],3,[869,759]),
  (1427,[23,31],2,[1014,810]),
  (1483,[13,19],2,[882,1199]),
  (1499,[107],2,[1400]),
  (1559,[41],19,[1314]),
  (1571,[157],2,[43]),
  (1627,[271],3,[333]),
  (1787,[47],2,[356]),
  (1847,[71],5,[468]),
  (1871,[11,17],14,[55,1146]),
  (1979,[23,43],2,[1317,1519]),
  (2003,[11,13],5,[980,599]),
  (2083,[347],2,[1554]),
  (2131,[71],2,[183]),
  (2243,[59],2,[155]),
  (2311,[7,11],3,[1557,1534]),
  (2339,[167],2,[234]),
  (2347,[17,23],3,[1851,932]),
  (2531,[11,23],2,[1083,996]),
  (2591,[7,37],7,[1079,758]),
  (2699,[71],2,[2506]),
  (2711,[271],7,[1481]),
  (2731,[7,13],3,[967,606]),
  (2887,[13,37],5,[418,1633]),
  (2903,[1451],5,[121]),
  (2927,[11,19],5,[2657,2544]),
  (2939,[113],2,[2492]),
  (3163,[17,31],3,[1663,304]),
  (3191,[11,29],11,[340,1039]),
  (3299,[97],2,[2776]),
  (3307,[19,29],2,[264,3069]),
  (3371,[337],2,[1239]),
  (3391,[113],3,[2710]),
  (3539,[61],2,[752]),
  (3571,[7,17],2,[936,1151]),
  (3911,[17,23],13,[3501,1104]),
  (4003,[23,29],2,[1961,1192]),
  (4219,[19,37],2,[1998,673]),
  (4463,[97],5,[2557]),
  (4523,[17,19],5,[466,4380]),
  (4703,[2351],5,[196]),
  (4831,[7,23],3,[1231,1412]),
  (4903,[19,43],3,[1009,788]),
  (4931,[17,29],6,[583,3570]),
  (5039,[229],11,[874]),
  (5107,[23,37],2,[298,4488]),
  (5171,[11,47],2,[3760,2992]),
  (5279,[13,29],7,[5198,1625]),
  (5659,[23,41],2,[271,5414]),
  (5843,[127],2,[3562])
]

private def pchunk2 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (5867,[419],5,[1830]),
  (6007,[11,13],3,[1704,931]),
  (6043,[19,53],5,[4832,3707]),
  (6091,[7,29],7,[1226,3205]),
  (6271,[11,19],11,[2881,4652]),
  (6287,[449],7,[4361]),
  (6491,[11,59],2,[1063,5417]),
  (6883,[31,37],2,[1683,6021]),
  (6911,[691],7,[3372]),
  (6971,[17,41],2,[5236,923]),
  (7027,[1171],2,[5577]),
  (7243,[17,71],2,[1136,3374]),
  (7411,[13,19],2,[6714,6930]),
  (7459,[113],2,[5218]),
  (7487,[197],5,[2258]),
  (7499,[163],2,[646]),
  (7591,[11,23],6,[5417,1949]),
  (8627,[227],2,[3929]),
  (8779,[11,19],11,[6068,5351]),
  (8807,[17,37],5,[1137,8605]),
  (8867,[13,31],2,[7391,3741]),
  (8971,[13,23],2,[3263,6727]),
  (9007,[19,79],3,[5491,3381]),
  (9011,[17,53],2,[5686,7138]),
  (9283,[13,17],2,[1880,5129]),
  (9431,[23,41],7,[7666,7711]),
  (9463,[19,83],3,[6531,6606]),
  (9619,[229],2,[6054]),
  (9791,[11,89],11,[3431,1704]),
  (9859,[31,53],2,[3176,534]),
  (10627,[11,23],5,[407,8102]),
  (10739,[13,59],6,[5058,324]),
  (10847,[17,29],5,[10307,1699]),
  (11059,[19,97],10,[4334,6582]),
  (11243,[11,73],5,[1875,4369]),
  (11311,[13,29],3,[4907,3474]),
  (11383,[271],5,[1210]),
  (11471,[31,37],11,[7362,4372]),
  (11731,[17,23],3,[2554,7388]),
  (12071,[17,71],11,[3067,6470]),
  (12211,[11,37],2,[5157,10572]),
  (12503,[19,47],5,[11847,1457]),
  (12923,[13,71],2,[710,204]),
  (12959,[19,31],7,[1943,5925]),
  (13331,[31,43],2,[4902,1349]),
  (13399,[11,29],3,[10715,377]),
  (13567,[17,19],3,[11924,1212]),
  (13759,[2293],6,[1205]),
  (14323,[11,31],5,[2467,2051]),
  (14327,[19,29],5,[7610,6669])
]

private def pchunk3 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (14431,[13,37],3,[8085,8644]),
  (14479,[127],3,[8358]),
  (14503,[2417],3,[5598]),
  (14939,[11,97],2,[175,662]),
  (15107,[13,83],2,[6728,13015]),
  (15439,[31,83],3,[15220,6490]),
  (15467,[19,37],5,[5100,6493]),
  (16567,[251],3,[15681]),
  (16927,[13,31],6,[6954,12642]),
  (16987,[149],3,[8619]),
  (17291,[13,19],6,[2709,1176]),
  (17491,[11,53],3,[10644,10972]),
  (17539,[37,79],3,[9401,12534]),
  (17579,[17,47],2,[3061,1504]),
  (17599,[419],6,[7240]),
  (18043,[31,97],2,[8385,860]),
  (18191,[17,107],29,[960,4925]),
  (18371,[167],11,[11524]),
  (18539,[23,31],6,[8637,8127]),
  (18583,[163],3,[14429]),
  (18787,[31,101],2,[9175,18714]),
  (18911,[31,61],14,[14786,17232]),
  (19183,[139],3,[7845]),
  (19471,[11,59],11,[18792,6675]),
  (20011,[23,29],12,[6463,3840]),
  (20707,[17,29],5,[14122,8678]),
  (20747,[23,41],5,[12531,16397]),
  (21011,[191],2,[6142]),
  (21319,[17,19],14,[13796,14593]),
  (21391,[23,31],6,[15527,18913]),
  (21407,[11,139],5,[4887,20612]),
  (22067,[17,59],2,[9097,3101]),
  (22079,[19,83],7,[14255,10687]),
  (22679,[23,29],13,[11157,20717]),
  (23143,[19,29],5,[6881,11025]),
  (23371,[19,41],2,[13404,23150]),
  (23431,[11,71],3,[5786,15443]),
  (23623,[31,127],6,[22431,15830]),
  (24091,[11,73],7,[16200,5869]),
  (24179,[157],2,[9575]),
  (25439,[23,79],7,[7370,16597]),
  (25603,[251],2,[16034]),
  (26107,[229],2,[14336]),
  (26183,[19,53],5,[12568,12670]),
  (27611,[251],2,[23008]),
  (27691,[13,71],3,[4121,7586]),
  (27779,[19,43],2,[22671,25564]),
  (28211,[13,31],2,[3856,2847]),
  (28843,[19,23],2,[24225,28581]),
  (29023,[691],3,[12050])
]

private def pchunk4 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (29231,[37,79],13,[16136,27217]),
  (29387,[2099],2,[287]),
  (29947,[23,31],3,[28209,19350]),
  (30071,[31,97],13,[3475,26605]),
  (30091,[17,59],21,[7110,23574]),
  (30211,[19,53],2,[7288,8752]),
  (30319,[31,163],3,[27558,11643]),
  (30431,[179],11,[18963]),
  (31063,[31,167],3,[5319,7187]),
  (31511,[23,137],7,[7465,30930]),
  (31799,[1223],11,[21496]),
  (32063,[23,41],5,[10353,13466]),
  (32423,[29,43],5,[8000,9090]),
  (32803,[11,71],5,[17708,30306]),
  (33023,[19,79],5,[20214,17521]),
  (33287,[17,89],5,[18790,9657]),
  (34511,[17,29],7,[30196,7671]),
  (35527,[191],3,[20337]),
  (35531,[17,19],6,[19052,18893]),
  (36479,[23,61],7,[33506,35367]),
  (36643,[197],3,[18523]),
  (38039,[13,19],7,[18339,25241]),
  (38767,[13,71],5,[33534,19797]),
  (39371,[31,127],2,[12642,17915]),
  (39607,[23,41],3,[8858,17663]),
  (40427,[29,41],2,[18208,5847]),
  (40471,[19,71],3,[14740,39446]),
  (41231,[19,31],7,[15164,27894]),
  (41999,[23,83],11,[23851,38934]),
  (42331,[17,83],3,[40929,11245]),
  (42683,[21341],2,[14228]),
  (42979,[19,29],3,[33969,18982]),
  (43891,[7,11,19],3,[29228,374,14871]),
  (45319,[13,83],3,[10650,15162]),
  (45943,[19,31],6,[37192,29307]),
  (46091,[419],2,[35025]),
  (46399,[19,37],3,[26823,37173]),
  (46411,[13,17],3,[28296,30808]),
  (46691,[23,29],2,[25839,38879]),
  (47059,[23,31],2,[21439,8104]),
  (47843,[1259],2,[31997]),
  (48247,[17,43],3,[14881,37990]),
  (48299,[31,41],2,[46816,22752]),
  (49391,[449],11,[31970]),
  (51199,[23,53],12,[26348,36010]),
  (51239,[17,137],23,[10020,24378]),
  (51563,[29,127],2,[46375,46154]),
  (51871,[13,19],7,[18137,42848]),
  (51899,[337],2,[11400]),
  (52027,[23,29],2,[20131,38604])
]

private def pchunk5 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (52259,[29,53],2,[49771,8609]),
  (52711,[251],23,[26587]),
  (52859,[19,107],6,[4970,10442]),
  (53087,[19,127],5,[2553,31153]),
  (54367,[17,41],5,[31810,36612]),
  (55291,[19,97],11,[23015,53664]),
  (55667,[2141],2,[22211]),
  (58787,[17,19],2,[29122,24109]),
  (59467,[17,53],2,[45093,43051]),
  (60611,[19,29],10,[55791,10056]),
  (60763,[19,41],3,[22195,26570]),
  (60919,[13,71],3,[29716,60587]),
  (62459,[17,167],6,[31169,10532]),
  (62791,[13,23],3,[2110,3795]),
  (63727,[19,43],6,[29641,51930]),
  (63803,[23,73],2,[43173,39004]),
  (64091,[17,29],2,[24126,17168]),
  (64231,[2141],12,[28692]),
  (66463,[19,53],10,[2648,63593]),
  (66947,[17,179],2,[58551,32770]),
  (67679,[19,137],19,[48225,29857]),
  (67759,[491],6,[25133]),
  (68443,[17,61],5,[67226,16839]),
  (69191,[17,37],11,[51541,180]),
  (70123,[29,31],2,[69348,27607]),
  (70379,[457],6,[68444]),
  (70991,[31,229],7,[63687,29771]),
  (71707,[19,37],2,[35123,49128]),
  (72727,[23,31],7,[16356,12379]),
  (72931,[11,13,17],10,[34259,7567,38693]),
  (73679,[17,197],14,[65480,21336]),
  (75571,[11,229],2,[55360,43063]),
  (76039,[23,29],12,[13626,61929]),
  (78707,[29,59],2,[72862,61614]),
  (79231,[19,139],3,[74528,29194]),
  (81283,[23,31],2,[48286,31105]),
  (81839,[29,83],7,[3017,58356]),
  (83227,[13,97],5,[25506,29182]),
  (83471,[491],11,[68164]),
  (83639,[31,71],19,[43387,63659]),
  (84011,[31,271],6,[27000,75110]),
  (84631,[13,31],6,[25518,64137]),
  (85331,[23,53],2,[72003,56863]),
  (86711,[23,29],7,[32103,63269]),
  (87011,[11,113],2,[60059,33256]),
  (87991,[419],6,[23938]),
  (88427,[19,179],2,[60545,49294]),
  (89231,[8923],14,[16069]),
  (89431,[11,271],11,[70517,38054]),
  (89959,[29,47],3,[31871,29374])
]

private def pchunk6 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (90023,[23,103],5,[76268,42509]),
  (90403,[19,61],3,[85609,32749]),
  (91183,[13,167],3,[88544,22361]),
  (91771,[19,23],2,[77310,72353]),
  (93703,[23,97],5,[64413,26365]),
  (95723,[19,229],2,[40745,50640]),
  (99679,[449],6,[48990]),
  (101347,[19,127],2,[18531,62161]),
  (101531,[13,71],2,[99320,6092]),
  (102031,[19,179],3,[90981,44499]),
  (102103,[11,13,17],5,[67209,30331,88969]),
  (105691,[13,271],2,[27061,102292]),
  (106591,[11,17,19],3,[60461,83536,30765]),
  (108187,[19,73],5,[32771,16932]),
  (108263,[19,37],5,[69301,10888]),
  (108571,[11,47],3,[93266,90271]),
  (111211,[337],7,[93148]),
  (111827,[17,23],2,[15305,72005]),
  (112139,[19,227],2,[42282,34154]),
  (112927,[29,59],5,[45606,62634]),
  (113279,[19,271],11,[79127,38800]),
  (114311,[23,71],7,[97436,107886]),
  (114479,[17,37],7,[20166,104396]),
  (115571,[13,127],2,[10388,38967]),
  (115963,[11,251],2,[15334,84765]),
  (116791,[17,229],6,[116028,56792]),
  (118691,[13,83],2,[56726,57313]),
  (119783,[17,271],5,[78214,69599]),
  (119923,[23,79],3,[117813,15044]),
  (123007,[19,83],3,[68419,21695]),
  (123311,[19,59],11,[123056,25114]),
  (128111,[557],7,[21543]),
  (128591,[11,167],14,[18927,127872]),
  (130211,[449],2,[92400]),
  (133631,[23,83],7,[2770,101129]),
  (136943,[23,229],5,[67786,13852]),
  (137219,[23,157],2,[134398,25368]),
  (138139,[11,13,23],10,[27156,29761,107223]),
  (138731,[13873],6,[95405]),
  (140071,[23,29],30,[41504,78078]),
  (141307,[2141],3,[8734]),
  (144671,[23,37],7,[20511,50038]),
  (144899,[5573],2,[18778]),
  (145267,[31,71],2,[57891,142917]),
  (149111,[31,37],7,[86674,145464]),
  (149731,[23,31],10,[78068,100694]),
  (154571,[29,41],6,[134262,64]),
  (154883,[23,37],2,[56572,113082]),
  (155167,[2351],3,[53479]),
  (158731,[13,37],11,[129477,12345])
]

private def pchunk7 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (158747,[23,29],5,[61421,130308]),
  (158863,[29,83],10,[132222,151939]),
  (161591,[13,113],11,[36559,109804]),
  (162059,[23,271],2,[152836,124]),
  (162691,[17,29],7,[21128,146733]),
  (164011,[11,71],7,[41642,77676]),
  (164663,[29,167],5,[15596,3747]),
  (167191,[5573],3,[731]),
  (170347,[29,89],7,[160755,100567]),
  (175523,[31,149],2,[934,16095]),
  (178487,[19,61],7,[85417,73756]),
  (179999,[23,43],7,[147673,44150]),
  (186187,[11,13,31],2,[16443,127561,159600]),
  (188791,[29,31],7,[35078,110848]),
  (188831,[821],11,[13563]),
  (189463,[13,347],3,[9686,172581]),
  (190763,[23,29],11,[18033,119629]),
  (192271,[17,29],3,[164717,191172]),
  (194371,[19,31],2,[183385,96929]),
  (196307,[8923],2,[57931]),
  (196727,[31,167],5,[166897,106645]),
  (198031,[23,41],6,[67603,33873]),
  (198491,[863],2,[188888]),
  (199343,[17,41],5,[191811,147213]),
  (199811,[29,53],6,[139744,172619]),
  (208319,[557],11,[136564]),
  (208391,[13,229],7,[90010,98938]),
  (210019,[29,71],12,[167597,5444]),
  (213599,[19,73],11,[154908,164020]),
  (214891,[19,29],14,[16136,154407]),
  (221807,[19,449],5,[60216,146398]),
  (222779,[29,167],2,[148978,79749]),
  (223211,[17,101],6,[139473,127790]),
  (223823,[29,227],5,[173303,59226]),
  (224071,[11,97],6,[143086,42271]),
  (224467,[19,179],2,[34866,102830]),
  (226367,[23,37],5,[62515,31411]),
  (227011,[23,47],3,[189091,2781]),
  (229711,[19,31],12,[104390,40843]),
  (230891,[2099],10,[36980]),
  (231611,[23,53],6,[44096,103796]),
  (233663,[19,43],5,[72802,82474]),
  (236471,[17,107],11,[91946,92049]),
  (236699,[29,53],2,[67542,9356]),
  (246611,[13,271],2,[83258,56254]),
  (251483,[23,71],2,[231178,172805]),
  (256939,[17,229],2,[84428,50892]),
  (257687,[17,53],10,[228015,12500]),
  (258611,[2351],6,[176611]),
  (258971,[29,47],2,[180211,133149])
]

private def pchunk8 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (260339,[19,31],2,[124837,133044]),
  (264083,[1451],2,[126028]),
  (266047,[29,139],3,[14758,37528]),
  (266663,[23,31],10,[12284,32730]),
  (267671,[29,71],17,[156559,227286]),
  (268091,[19,83],2,[190059,172914]),
  (269179,[13,17,29],3,[248726,247224,135862]),
  (275159,[557],11,[182830]),
  (278071,[23,31],3,[80918,68088]),
  (278279,[13,139],7,[129574,275147]),
  (278807,[23,29],5,[150037,19189]),
  (281291,[1223],2,[6758]),
  (286927,[29,97],3,[261868,14858]),
  (288839,[691],11,[67322]),
  (292147,[29,73],2,[85369,78601]),
  (298759,[29,101],3,[39439,90375]),
  (304063,[17,271],3,[218826,267906]),
  (305423,[691],5,[50968]),
  (308491,[13,113],19,[32499,286590]),
  (310727,[19,37],7,[189868,78661]),
  (317087,[29,71],7,[251213,62801]),
  (317491,[19,557],3,[243545,37464]),
  (319639,[29,167],3,[50365,191047]),
  (319931,[23,107],6,[111629,40153]),
  (321091,[11,139],2,[94988,249605]),
  (322631,[11,419],7,[92108,55619]),
  (328043,[31,37],2,[237877,186366]),
  (336227,[29,31],2,[55418,243328]),
  (336491,[11,19,23],10,[82391,49198,115426]),
  (340919,[37,271],13,[235936,220736]),
  (352411,[691],2,[20485]),
  (353123,[2293],2,[247018]),
  (354091,[29,37],2,[294249,49451]),
  (355811,[13,17,23],2,[207885,80327,278581]),
  (356831,[2099],13,[8547]),
  (357239,[19,79],7,[200697,1274]),
  (364183,[23,29],3,[120656,338296]),
  (365471,[23,227],13,[37709,11408]),
  (367819,[5573],2,[24090]),
  (369071,[17,167],29,[8593,356225]),
  (370679,[29,83],7,[183948,329865]),
  (373199,[23,61],7,[187844,81496]),
  (375667,[29,127],2,[5030,307018]),
  (376531,[11,163],10,[11583,369897]),
  (377059,[29,197],2,[99939,106781]),
  (377287,[691],10,[371142]),
  (383839,[19,37],11,[143698,256524]),
  (385771,[11,167],7,[71241,239623]),
  (386431,[1171],3,[77559]),
  (387031,[19,97],3,[132626,232226])
]

private def pchunk9 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (389299,[23,31],2,[381784,11089]),
  (389663,[2141],5,[362258]),
  (389819,[29,47],2,[88533,19633]),
  (398311,[17,71],3,[175332,79083]),
  (403547,[17,83],2,[137206,298585]),
  (407219,[29,59],2,[69184,17897]),
  (420671,[31,59],11,[322754,106573]),
  (421279,[13,491],15,[333065,315603]),
  (422111,[17,191],7,[150471,202321]),
  (424271,[11,19,29],11,[337166,405109,54594]),
  (426427,[13,71],3,[358553,378159]),
  (428231,[17,229],11,[145286,186781]),
  (430883,[23,29],2,[290611,272552]),
  (434011,[23,37],7,[85087,174336]),
  (435371,[17,197],6,[340267,51233]),
  (439583,[29,53],5,[194331,190048]),
  (439891,[31,43],7,[27881,93283]),
  (447331,[31,37],2,[146648,41480]),
  (448631,[13,17,29],14,[164169,67475,88562]),
  (457403,[1223],2,[305242]),
  (459383,[19,157],5,[27227,451583]),
  (461891,[13,17,19],18,[19054,150138,411365]),
  (464647,[23,37],5,[83186,386598]),
  (470867,[1259],2,[38316]),
  (474307,[23,491],11,[333113,363593]),
  (487831,[23,101],3,[303943,268282]),
  (488567,[23,43],5,[193180,260496]),
  (493711,[2351],3,[431479]),
  (496211,[13,347],2,[122039,443073]),
  (504527,[19,71],7,[490134,287236]),
  (509543,[23,53],5,[107209,158214]),
  (520031,[17,19,23],7,[163533,361811,249398]),
  (524591,[19,251],7,[358495,426233]),
  (525199,[19,271],11,[278326,439342]),
  (527099,[19,97],2,[402900,40244]),
  (528991,[11,229],3,[186947,387062]),
  (530063,[29,37],5,[326935,524044]),
  (531623,[23,127],5,[463551,316466]),
  (532267,[19,23,29],5,[100422,495209,150855]),
  (535991,[13,19,31],14,[132296,409862,444204]),
  (538799,[23,53],7,[93358,205235]),
  (542939,[29,37],6,[177132,265738]),
  (544919,[31,47],7,[243297,447508]),
  (549011,[11,23,31],7,[361488,363341,24135]),
  (554467,[31,271],3,[422160,91054]),
  (554611,[19,139],2,[179384,38774]),
  (559703,[19,103],5,[494486,3513]),
  (564979,[29,191],2,[86412,337039]),
  (572867,[29,83],2,[300383,71631]),
  (580471,[1759],13,[338309])
]

private def pchunk10 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (582727,[29,197],5,[374553,351293]),
  (591791,[31,83],14,[555139,302855]),
  (593447,[23,97],5,[107314,86850]),
  (598967,[29,449],5,[480857,12156]),
  (606299,[31,127],7,[464914,526037]),
  (606971,[13,23,29],2,[93298,382958,139703]),
  (609179,[23,41],6,[363195,178655]),
  (612067,[19,59],2,[567508,470450]),
  (614279,[29,89],7,[476213,445108]),
  (614483,[31,53],2,[614476,465584]),
  (620311,[29,31],6,[410631,99053]),
  (624031,[31,61],7,[235516,110163]),
  (624683,[967],2,[601420]),
  (626011,[11,271],15,[216777,356698]),
  (627947,[23,73],2,[602641,69687]),
  (628811,[13,691],2,[498116,274389]),
  (629591,[29,167],7,[628377,569927]),
  (639731,[13,19,37],6,[293452,80167,337145]),
  (646991,[29,97],7,[519646,104181]),
  (651067,[17,491],2,[533383,26719]),
  (661607,[29,61],5,[447329,618765]),
  (663587,[31,139],2,[358323,332804]),
  (665419,[19,449],17,[227130,511532]),
  (685271,[29,139],11,[174421,399332]),
  (688403,[29,83],5,[294015,25208]),
  (690119,[19,127],11,[455306,178400]),
  (697111,[1223],6,[259800]),
  (708527,[17,229],5,[538165,269915]),
  (710791,[29,43],3,[297003,316865]),
  (719671,[23,149],3,[262044,330079]),
  (726331,[31,71],7,[693253,306170]),
  (735263,[1759],5,[267231]),
  (738583,[17,557],6,[222118,270297]),
  (753611,[13,17,31],6,[276967,47215,23411]),
  (756467,[1171],2,[58066]),
  (777479,[1759],29,[209108]),
  (778163,[31,163],5,[504946,276250]),
  (782231,[23,179],7,[669081,767154]),
  (782783,[13,17,23],7,[11769,679236,2166]),
  (791431,[31,37],12,[193826,51060]),
  (797611,[2417],2,[611559]),
  (803591,[29,163],38,[711341,174073]),
  (809507,[29,821],2,[416587,174144]),
  (819911,[13,17,53],7,[113758,768129,710327]),
  (820991,[29,149],13,[351996,426329]),
  (839087,[29,37],5,[775964,597959]),
  (843779,[23,83],2,[545351,546507]),
  (850403,[23,139],2,[838272,559974]),
  (853007,[29,191],5,[309562,35032]),
  (861043,[19,83],2,[693347,253291])
]

private def pchunk11 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (870367,[23,53],5,[112641,156745]),
  (870871,[11,13,29],11,[838284,750962,440044]),
  (886007,[23,103],10,[304912,418219]),
  (889043,[23,251],2,[56653,713762]),
  (896323,[21341],7,[378885]),
  (903211,[11,17,23],2,[386202,293596,60193]),
  (903527,[31,59],5,[209423,263645]),
  (910471,[31,89],3,[51040,511920]),
  (922531,[23,191],2,[516562,919341]),
  (930931,[11,13,31],7,[60824,317840,686128]),
  (960527,[23,157],7,[183794,955681]),
  (962303,[31,83],5,[254096,97129]),
  (967139,[31,821],6,[253728,327745]),
  (984539,[1259],2,[212971]),
  (1001743,[23,61],10,[912097,666942]),
  (1008331,[29,61],3,[764653,371374]),
  (1012691,[17,23,37],2,[819307,993898,806871]),
  (1014287,[5573],5,[661794]),
  (1020163,[29,41],5,[65618,384122]),
  (1036831,[19,107],11,[406049,476138]),
  (1045799,[29,73],17,[997605,535970]),
  (1056667,[19,23,31],2,[360359,833282,473330]),
  (1062671,[17,19,47],14,[297956,224751,705618]),
  (1069811,[17,29,31],7,[790548,814757,879164]),
  (1069927,[29,43],3,[732878,235760]),
  (1070491,[2099],2,[527316]),
  (1101431,[17,19,31],7,[594912,508373,863318]),
  (1109291,[23,53],2,[458849,453400]),
  (1113971,[13,19,41],2,[205926,438346,589542]),
  (1120811,[19,347],2,[130972,29174]),
  (1128427,[17,23,37],2,[307948,807440,1122025]),
  (1131131,[13,113],6,[864417,348109]),
  (1137811,[23,97],11,[582018,443441]),
  (1138831,[11,17,29],12,[707364,750420,32010]),
  (1139191,[23,127],15,[582630,405138]),
  (1140803,[29,89],5,[402396,274487]),
  (1151243,[29,863],2,[494077,429807]),
  (1157899,[1451],2,[38027]),
  (1159339,[31,271],2,[1133259,302754]),
  (1168987,[2141],3,[528349]),
  (1173631,[29,71],6,[60767,129159]),
  (1176911,[17,23,43],7,[607473,21471,977155]),
  (1179179,[13,19,31],2,[1135286,717406,471204]),
  (1193011,[13,19,23],2,[434071,165124,791801]),
  (1195679,[23,139],7,[768207,145997]),
  (1206691,[29,73],10,[191389,124198]),
  (1220363,[17,251],5,[331191,641171]),
  (1230631,[19,127],3,[1129662,107620]),
  (1231231,[11,13,41],3,[350241,447233,115491]),
  (1235807,[29,149],10,[595226,347810])
]

private def pchunk12 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (1240207,[19,23,43],5,[789296,311836,636818]),
  (1247291,[17,23,29],2,[337622,324542,1197282]),
  (1250771,[29,227],2,[916511,630096]),
  (1272811,[11,19,29],3,[905294,1212073,301452]),
  (1297739,[37,71],2,[171706,744385]),
  (1299211,[31,127],7,[129040,458035]),
  (1301939,[31,83],2,[587153,1028176]),
  (1311619,[17,167],3,[1000715,801050]),
  (1313863,[1171],3,[266460]),
  (1317671,[23,337],11,[641737,110658]),
  (1318283,[29,191],2,[13081,1287748]),
  (1332319,[19,29,31],6,[449144,244249,149586]),
  (1333991,[17,19,59],7,[1186200,246090,189992]),
  (1336031,[29,271],11,[182106,1185319]),
  (1358611,[23,179],2,[805416,243892]),
  (1360591,[11,19,31],3,[431340,1313930,844802]),
  (1361831,[31,191],7,[125123,821527]),
  (1363027,[23,83],2,[164619,272237]),
  (1365911,[19,79],14,[379811,79733]),
  (1371991,[29,83],3,[913579,934707]),
  (1385099,[29,167],2,[183530,912761]),
  (1389623,[29,97],5,[604106,619132]),
  (1402127,[23,163],5,[996290,550516]),
  (1408111,[17,251],6,[948317,567725]),
  (1410683,[23,337],5,[1322409,220841]),
  (1411411,[11,13,47],2,[408906,342558,983366]),
  (1426063,[31,41],3,[258663,1352933]),
  (1430279,[31,59],7,[1364151,1268704]),
  (1440011,[13,19,53],6,[145154,1422420,1230533]),
  (1452991,[11,17,37],7,[708199,173837,1015523]),
  (1490171,[19,23,31],6,[1107848,1309851,360205]),
  (1493207,[23,227],5,[330758,885149]),
  (1504231,[13,19,29],22,[730369,126220,927587]),
  (1520923,[17,31,37],2,[392304,1467670,1403046]),
  (1527791,[17,19,43],13,[661711,545951,178090]),
  (1528627,[19,23,53],2,[1120214,926667,1136457]),
  (1533643,[19,1223],2,[1100320,564014]),
  (1544159,[37,271],7,[1093357,988014]),
  (1552643,[19,449],2,[1234931,1448869]),
  (1563739,[19,29,43],10,[1253745,1103668,906112]),
  (1575731,[17,23,31],2,[1200726,904353,88620]),
  (1600691,[1759],7,[216769]),
  (1616231,[2099],7,[1484683]),
  (1621699,[17,1223],3,[1425393,1421238]),
  (1630471,[23,139],3,[638879,534391]),
  (1634011,[31,251],37,[1527699,945110]),
  (1645927,[11927],6,[951220]),
  (1647031,[11,23,31],6,[1112585,141227,1539886]),
  (1658623,[23,101],5,[515325,288197]),
  (1669571,[23,61],2,[233654,421488])
]

private def pchunk13 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (1671671,[13,167],11,[950617,1105018]),
  (1702823,[29,157],5,[1213883,178247]),
  (1708411,[31,167],2,[631704,336131]),
  (1709203,[29,47],5,[491796,1672703]),
  (1721183,[31,71],5,[783027,441860]),
  (1735423,[19,1171],5,[917398,765463]),
  (1759363,[23,61],2,[965635,900330]),
  (1766507,[29,229],5,[623158,724300]),
  (1807571,[29,271],2,[1549366,219736]),
  (1810271,[2351],7,[78639]),
  (1816387,[29,73],3,[596926,716832]),
  (1822367,[17,19,31],5,[214702,1734183,35187]),
  (1831831,[11,13,61],11,[1335487,1148893,548497]),
  (1836979,[2141],2,[941891]),
  (1843447,[31,53],3,[1678026,1255236]),
  (1865839,[19,1259],3,[1608969,1584717]),
  (1876631,[19,83],7,[1059593,1622585]),
  (1878911,[19,29,31],11,[869915,645927,806708]),
  (1905131,[37,271],2,[618193,979552]),
  (1907231,[17,863],7,[730740,769680]),
  (1913003,[23,457],2,[1281862,872818]),
  (1924963,[23,29,37],2,[379575,527427,788947]),
  (1927399,[29,53],3,[1812572,1879963]),
  (1929071,[13,19,71],11,[502026,96426,50764]),
  (1939939,[13,17,19],2,[270677,1270597,123636]),
  (1955747,[37,107],2,[1574225,1692502]),
  (1959091,[19,491],3,[288526,981991]),
  (1967071,[17,19,29],12,[650645,287072,902065]),
  (1993531,[11,863],2,[1071791,222626]),
  (2004083,[2293],2,[1865484]),
  (2004539,[29,107],2,[1657567,1932659]),
  (2039423,[17,19,41],5,[1856418,1050449,702727]),
  (2040107,[1451],2,[436146]),
  (2045023,[29,73],3,[1127072,2009191]),
  (2046311,[23,31,41],11,[602374,115016,1185838]),
  (2056891,[23,271],3,[698555,905699]),
  (2094979,[19,23,47],2,[1215746,1804146,1188537]),
  (2111539,[23,107],2,[1987102,821716]),
  (2113931,[23,101],2,[78058,1573259]),
  (2114971,[13,17,29],15,[1214450,282312,600686]),
  (2125579,[17,229],11,[276525,775618]),
  (2136011,[37,251],2,[1594060,1446908]),
  (2150383,[19,1451],6,[1190769,1912543]),
  (2157539,[31,89],2,[1898726,540084]),
  (2175083,[17,19,37],2,[1419902,1191,1751223]),
  (2213843,[23,149],5,[1049336,1030030]),
  (2227919,[17,23,37],7,[1859667,132429,619988]),
  (2249171,[23,127],2,[611995,195810]),
  (2249183,[29,157],5,[731501,2167388]),
  (2255111,[19,83],11,[635269,441784])
]

private def pchunk14 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (2264611,[29,137],2,[589237,402392]),
  (2275859,[19,271],2,[295844,695218]),
  (2284019,[31,197],2,[1058447,859066]),
  (2300611,[17,347],11,[935965,223057]),
  (2304283,[19,29,41],2,[267306,2064010,203186]),
  (2323231,[13,23,37],3,[2159294,1380513,2120420]),
  (2335139,[29,163],2,[1682902,1193672]),
  (2336111,[23,1451],7,[541298,1030464]),
  (2342671,[31,229],6,[1972777,1123384]),
  (2347511,[21341],19,[711092]),
  (2348347,[13,17,23],3,[939555,1465337,1391993]),
  (2354899,[19,227],2,[1168573,1879210]),
  (2355079,[2099],3,[1854533]),
  (2380379,[13,29,41],2,[1774671,1173612,1869116]),
  (2381191,[17,23,29],13,[446709,2304991,899288]),
  (2387243,[17,491],5,[719968,1016943]),
  (2435863,[17,167],5,[1836341,1383955]),
  (2446879,[23,149],6,[96316,563640]),
  (2448443,[31,101],2,[2047107,2053263]),
  (2459731,[13,17,53],3,[1501845,325961,1832449]),
  (2477411,[17,19,59],2,[2113013,303338,652921]),
  (2478631,[11,29,37],14,[242518,590998,1795371]),
  (2497811,[2099],2,[2236914]),
  (2503183,[23,97],5,[1124698,1368673]),
  (2503931,[17,103],2,[1879887,2211247]),
  (2551979,[8923],2,[1622753]),
  (2572747,[2293],3,[16792]),
  (2574727,[5573],5,[676650]),
  (2583491,[17,167],2,[2379078,711381]),
  (2589203,[17,23,43],5,[353973,1253135,1294649]),
  (2593691,[17,19,73],2,[953420,2153227,1356922]),
  (2598311,[23,79],7,[1660184,575109]),
  (2624623,[13,19,23],5,[1641118,2598541,1695609]),
  (2629867,[19,23,59],2,[1969744,2207799,2284895]),
  (2654719,[29,73],3,[2283489,2600972]),
  (2661331,[19,23,29],3,[1065748,1022135,240461]),
  (2672671,[11,13,89],3,[2332751,2243579,2259531]),
  (2738191,[13,17,59],7,[1420565,828177,52086]),
  (2748731,[19,23,37],6,[2392952,702545,1098776]),
  (2772331,[31,271],7,[63608,431575]),
  (2795927,[23,457],5,[566124,2148895]),
  (2824823,[13,17,83],5,[1793757,419276,254492]),
  (2831011,[13,17,61],10,[516196,468446,2474618]),
  (2886907,[31,83],3,[2382606,2640085]),
  (2897311,[17,19,23],7,[1345299,1857274,2340855]),
  (2901911,[23,31,37],11,[1899291,2333735,781531]),
  (2916691,[17,19,43],2,[487594,1810774,1746449]),
  (2917643,[17,23,41],5,[2822071,302664,210207]),
  (2927027,[23,197],5,[2779660,1027186]),
  (2932271,[19,23,61],11,[400166,1657673,2342460])
]

private def pchunk15 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (2942759,[19,23,37],7,[1915511,469447,106810]),
  (2996027,[31,191],2,[2222451,1710398]),
  (3016859,[31,197],2,[1426021,681185]),
  (3061631,[2141],19,[2101541]),
  (3087167,[31,101],5,[2104510,1160349]),
  (3091111,[17,19,29],3,[504679,948534,806820]),
  (3117559,[23,29,41],6,[2088981,764572,1469849]),
  (3131311,[13,31,37],3,[1803841,2694839,1325165]),
  (3136603,[23,191],2,[1822837,1753210]),
  (3152059,[23,251],2,[260509,1528550]),
  (3165163,[13,17,31],2,[95172,1545347,791556]),
  (3199571,[17,29,59],2,[615385,533322,2320847]),
  (3206711,[17,1451],7,[917341,526006]),
  (3209431,[17,29,31],6,[118431,418558,2799990]),
  (3233231,[13,17,19],14,[1011375,3023286,1256889]),
  (3263287,[23,107],3,[2986343,494146]),
  (3279607,[37,79],5,[1527653,2839899]),
  (3294259,[37,71],2,[1758693,508761]),
  (3295111,[13,17,71],3,[1561712,648803,993061]),
  (3304291,[17,19,31],2,[3021315,232003,1214529]),
  (3309307,[13,19,29],3,[2476955,2493621,2660442]),
  (3346927,[19,157],5,[2009738,2292321]),
  (3362431,[19,347],3,[712861,2367976]),
  (3387931,[13,17,73],7,[452728,2001896,2937211]),
  (3419963,[19,23,43],2,[3016105,1306030,750170]),
  (3485171,[17,19,83],2,[3286382,884902,2441683]),
  (3489047,[19,491],5,[2047587,1521826]),
  (3512983,[31,101],3,[450867,3325453]),
  (3531683,[17,19,71],2,[3493117,3118509,749792]),
  (3543047,[37,127],5,[2620223,1768951]),
  (3543611,[31,71],10,[2321371,65889]),
  (3599779,[19,347],7,[1036531,1829968]),
  (3650791,[13,23,37],7,[596369,122985,2404677]),
  (3655103,[29,337],5,[933447,1801735]),
  (3726691,[23,491],2,[3648153,73052]),
  (3746471,[23,179],7,[1331394,3245381]),
  (3760639,[23,229],3,[1394713,564447]),
  (3780971,[23,967],19,[1826382,899604]),
  (3809963,[31,163],5,[2358800,96282]),
  (3813811,[11,13,127],10,[3245649,2221365,3360781]),
  (3830611,[17,29,37],3,[3275574,298068,3738412]),
  (3854159,[29,863],7,[35973,632127]),
  (3900359,[19,31,43],7,[3805145,2306240,760602]),
  (3943967,[8923],10,[1217837]),
  (3950291,[19,1223],2,[2749815,2751969]),
  (3967087,[23,89],3,[2736638,2550678]),
  (4027811,[19,29,43],2,[13983,424875,3546833]),
  (4088839,[31,89],6,[1100981,1653577]),
  (4094791,[17,31,37],14,[1937049,2858207,4091736]),
  (4122119,[29,71],7,[1452032,3863433])
]

private def pchunk16 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (4123211,[23,197],7,[580238,609645]),
  (4137563,[17,23,37],2,[576095,1952704,2775581]),
  (4174171,[11,13,139],3,[1532063,1231537,1953214]),
  (4222219,[13,19,37],2,[1571862,1084669,2374777]),
  (4281271,[19,29,37],3,[2792675,3159215,1062489]),
  (4291211,[5573],6,[3938669]),
  (4313191,[19,23,47],6,[3261100,4053413,3318266]),
  (4318511,[19,191],7,[2485232,3683263]),
  (4323679,[23,97],3,[1015770,1573797]),
  (4338491,[23,1451],2,[2423121,658860]),
  (4370939,[17,29,31],6,[3409534,4355903,544727]),
  (4395623,[17,23,73],5,[3280539,2414696,1968031]),
  (4422211,[17,23,29],3,[368445,402437,1257974]),
  (4441999,[37,107],3,[998177,927303]),
  (4460699,[11927],2,[3268632]),
  (4474471,[11,13,149],7,[251886,1878656,3175400]),
  (4481611,[21341],15,[318754]),
  (4494491,[13,449],2,[233194,3229513]),
  (4537391,[19,167],17,[2781964,2038015]),
  (4550731,[8923],2,[4488548]),
  (4578611,[23,1171],2,[1440321,1535741]),
  (4581331,[17,691],2,[1278565,2584877]),
  (4603171,[13,29,37],2,[3887158,2065713,2858245]),
  (4618483,[29,127],3,[1159858,2289291]),
  (4626007,[17,19,31],3,[3665009,4434367,2482980]),
  (4638791,[17,2099],19,[1987984,4342520]),
  (4640143,[31,101],3,[49396,4242199]),
  (4686343,[29,1171],3,[1577709,1569894]),
  (4712287,[34147],3,[3538]),
  (4744111,[19,29,41],6,[1368119,597966,4022715]),
  (4767311,[29,967],23,[3079831,1900066]),
  (4815931,[17,19,71],3,[411928,4596484,3756130]),
  (4827863,[29,337],5,[789843,1237807]),
  (4834699,[31,139],3,[4608552,2010244]),
  (4839187,[19,227],5,[3073004,3046876]),
  (4871959,[8923],6,[4413020]),
  (4881823,[19,229],7,[1168597,4116758]),
  (4901807,[23,1171],7,[4641970,149649]),
  (4920631,[13,31,37],12,[4242956,1333077,3904681]),
  (4921127,[23,29,31],10,[3339279,4371593,1369292]),
  (4991507,[23,491],2,[3416438,2850374]),
  (5001979,[29,89],2,[3156821,4077866]),
  (5017559,[19,1451],7,[83845,4102964]),
  (5051531,[2417],2,[3279906]),
  (5052503,[17,23,71],5,[4828007,138592,1710206]),
  (5063111,[29,79],11,[3318015,3033968]),
  (5078191,[29,449],6,[688702,2492519]),
  (5104523,[31,167],2,[4117792,2947330]),
  (5124263,[19,23,41],7,[1163495,347873,1076301]),
  (5167163,[29,89],2,[2455000,382997])
]

private def pchunk17 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (5178031,[13,17,71],3,[1532698,2086479,2928344]),
  (5258639,[34147],11,[1427743]),
  (5275271,[13,17,31],11,[1664019,3224817,5072043]),
  (5289311,[23,29,61],11,[1631629,90193,1756807]),
  (5341571,[2417],2,[2463364]),
  (5352647,[31,229],5,[807173,399766]),
  (5430811,[2351],2,[3516943]),
  (5442347,[17,1759],2,[645798,3331799]),
  (5449391,[23,29,43],17,[1959537,4753420,5236864]),
  (5450303,[17,19,59],5,[3268502,4346801,2204668]),
  (5482291,[37,449],2,[2286471,4190714]),
  (5521363,[17,19,37],3,[262271,353669,4550704]),
  (5533067,[19,31,61],2,[4352629,3224862,1831485]),
  (5566991,[17,229],22,[3674204,830370]),
  (5597971,[19,23,61],2,[4331611,1695525,5158890]),
  (5636731,[19,29,31],2,[2770014,4892296,1287598]),
  (5660899,[23,127],2,[4387143,398773]),
  (5676403,[29,101],3,[2330281,3385203]),
  (5735731,[13,191],2,[1253740,5036956]),
  (5759431,[23,491],3,[957479,2564158]),
  (5803019,[19,691],2,[5042700,5386325]),
  (5844931,[13,2141],7,[340455,4150559]),
  (5863859,[29,101],2,[3113870,1912930]),
  (5891939,[11927],2,[1475320]),
  (5915911,[13,197],6,[3064476,2754918]),
  (6024019,[13,17,59],2,[1578992,2801558,1683189]),
  (6047207,[19,23,37],5,[5295148,5485303,4620152]),
  (6165979,[23,491],7,[5684250,4392275]),
  (6202043,[17,23,103],5,[621523,1489881,4671093]),
  (6232799,[19,31,37],11,[4109577,5336692,5082068]),
  (6252091,[17,23,41],15,[1741136,4062020,3468170]),
  (6267731,[23,229],2,[4263028,2711448]),
  (6327707,[17,2417],2,[2593514,2468766]),
  (6333419,[17,23,89],2,[5947243,5329703,4245925]),
  (6359179,[29,227],12,[4807019,6080226]),
  (6463231,[19,23,29],6,[1095390,1422107,3238440]),
  (6477307,[23,251],11,[2082383,4512811]),
  (6506963,[29,31,47],2,[2265798,3967551,5156076]),
  (6515671,[19,23,71],7,[2877227,3349170,4940981]),
  (6580991,[23,31,71],21,[3308230,87388,4824052]),
  (6588011,[17,271],2,[125279,4441149]),
  (6624047,[19,23,53],11,[5156880,4198260,1033548]),
  (6641527,[23,149],3,[3733511,2299912]),
  (6798391,[11927],17,[3375325]),
  (6908971,[19,23,31],10,[1093077,3550451,5021576]),
  (6923047,[23,227],5,[5558221,1389766]),
  (6963919,[37,127],3,[3613747,6194420]),
  (6986491,[17,19,103],3,[805724,6778398,64628]),
  (7005571,[13,23,71],2,[3025431,6799604,830742]),
  (7017347,[23,31,37],2,[15737,2676711,3873729])
]

private def pchunk18 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (7065371,[23,139],6,[5215594,6527403]),
  (7137131,[13,23,31],2,[7121889,4194993,388947]),
  (7162247,[23,29,59],7,[4947460,3280660,6340361]),
  (7187363,[17,23,101],2,[7058601,372137,6516889]),
  (7206131,[19,23,97],2,[7105621,4019042,5893350]),
  (7319659,[29,31,59],2,[3332993,5970559,3488938]),
  (7396663,[19,23,31],6,[5893928,947150,607349]),
  (7397347,[19,347],3,[6362045,1319991]),
  (7436591,[31,149],7,[1605639,6844504]),
  (7470079,[19,23,37],6,[4450839,1785287,2441002]),
  (7516211,[19,179],2,[6976242,2464597]),
  (7546991,[23,157],7,[4986835,2634353]),
  (7616911,[19,23,83],7,[357425,1826047,964248]),
  (7678091,[23,251],6,[3568343,5464193]),
  (7730531,[23,29,61],2,[3266909,3684832,3697459]),
  (7845671,[19,347],7,[7285406,313882]),
  (7891423,[19,29,31],6,[2697115,5019657,3065761]),
  (7898983,[17,23,37],3,[4869603,1003772,5612327]),
  (7906471,[13,19,97],6,[2491177,2146035,7595879]),
  (7965079,[31,229],12,[2782852,2069254]),
  (7969391,[5573],11,[6172744]),
  (8036887,[17,19,29],3,[2609078,20027,5003900]),
  (8080271,[29,149],11,[669749,3192380]),
  (8081971,[17,23,53],2,[2651838,3257820,2250173]),
  (8139431,[29,127],11,[1982101,7505334]),
  (8192003,[19,23,103],2,[3976049,237246,6784225]),
  (8215411,[19,29,71],3,[6872074,1385244,4128142]),
  (8395531,[13,19,103],7,[787111,2847418,5890418]),
  (8411567,[29,449],5,[2194789,7939775]),
  (8690639,[19,1223],11,[2563212,7590814]),
  (8729059,[29,227],3,[5113907,6850085]),
  (8731031,[17,23,29],14,[2218563,333726,6932727]),
  (8781079,[23,197],3,[6414517,1580254]),
  (8798483,[31,97],5,[5988149,683941]),
  (8860567,[23,449],11,[3555190,5939567]),
  (8873723,[19,23,71],2,[632356,4732457,7190519]),
  (8892599,[17,31,59],7,[6381442,2929863,5984281]),
  (8903819,[19,179],7,[2102215,898572]),
  (8961959,[13873],13,[5590718]),
  (8998991,[13,29,31],11,[5370546,1051455,4984523]),
  (9004711,[13,2099],12,[880886,1399003]),
  (9045191,[17,691],11,[8224895,5119001]),
  (9102787,[17,19,61],5,[6006436,8075989,8740696]),
  (9292711,[17,19,137],7,[3087511,2923109,5278960]),
  (9403367,[23,29,53],5,[8964256,4480297,4030687]),
  (9453599,[23,157],7,[8719451,8538152]),
  (9532811,[31,191],2,[9044151,9475622]),
  (9558407,[19,1759],11,[164590,1555841]),
  (9603931,[19,29,83],3,[1999966,7659967,5092784]),
  (9632507,[19,31,37],2,[3211257,1088474,7433858])
]

private def pchunk19 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (9648011,[19,29,103],2,[8743578,6276295,7117040]),
  (9656827,[29,127],2,[4648495,9345783]),
  (9695687,[29,167],5,[1401624,8221130]),
  (9832271,[31,197],7,[4342521,230297]),
  (9855187,[29,271],2,[2269283,9730682]),
  (9859543,[21341],3,[7552908]),
  (10005623,[31,863],5,[862220,75336]),
  (10011607,[8923],3,[2837861]),
  (10068367,[19,31,37],3,[3399799,3320736,3404280]),
  (10072943,[23,1171],5,[6211443,2386265]),
  (10120111,[13,337],3,[3351479,9523075]),
  (10227779,[23,29,41],2,[4443684,7012139,2095063]),
  (10276631,[23,491],7,[164810,5587665]),
  (10345171,[23,29,47],2,[6389272,9187088,5288442]),
  (10368931,[13,2417],10,[2066738,7424414]),
  (10373507,[19,23,83],5,[1385506,800085,4653520]),
  (10380371,[13,17,61],6,[7145485,428653,4042163]),
  (10420411,[13,347],2,[5886375,4880219]),
  (10569283,[29,139],2,[4232121,511422]),
  (10595047,[17,19,71],5,[4983430,4167485,7002228]),
  (10649311,[17,19,157],3,[754201,7103263,5056864]),
  (10683311,[29,197],7,[970946,398445]),
  (10694531,[17,19,43],11,[2921623,351526,632447]),
  (10700383,[19,23,53],11,[10377932,10044741,2925873]),
  (10804067,[23,29,89],2,[380061,6878752,10670424]),
  (10826791,[17,23,71],12,[2108054,9599973,5880827]),
  (10908119,[23,29,37],23,[156830,9157952,1545012]),
  (11030111,[17,23,31],7,[5422362,7439662,3915916]),
  (11036299,[17,29,41],10,[5152226,7661930,9043213]),
  (11109671,[17,457],11,[1169793,846040]),
  (11128643,[19,23,107],5,[4818141,2612091,9951863]),
  (11221211,[13,19,59],6,[10927055,10590025,8854581]),
  (11238307,[31,37,71],5,[3425777,2926297,7725158]),
  (11401699,[23,29,37],2,[9499673,8123567,7226205]),
  (11428931,[23,37,79],6,[7779832,2824526,5313411]),
  (11437427,[29,197],5,[7621048,869912]),
  (11521483,[11927],2,[2910653]),
  (11532431,[19,23,29],11,[3528434,6139240,1724616]),
  (11645899,[37,251],2,[7405210,4224856]),
  (11658011,[23,557],2,[6113718,11272572]),
  (11662171,[17,1759],10,[6665721,3433799]),
  (11665831,[23,29,53],3,[8117371,990969,7682607]),
  (11757923,[23,1223],2,[6604923,752588]),
  (11809799,[17,347],7,[3818925,5669800]),
  (11894191,[19,271],3,[4255055,10562263]),
  (11916763,[17,19,43],19,[8949809,1581936,8754505]),
  (12199331,[19,449],7,[7090923,8305900]),
  (12343871,[17,23,41],11,[5019846,7999335,5379822]),
  (12347611,[17,31,71],2,[4087462,2471813,2108441]),
  (12380971,[19,29,107],3,[10797314,1700916,10303359])
]

private def pchunk20 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (12450131,[19,23,37],2,[2604940,9274817,5803793]),
  (12460163,[19,2293],2,[5266459,8800644]),
  (12530263,[29,31,101],3,[5658503,10820555,2961681]),
  (12573859,[37,271],2,[3755346,10848247]),
  (12577111,[17,271],6,[229065,1186397]),
  (12587303,[23,31,97],5,[4541781,451349,2960646]),
  (12698347,[29,167],3,[8504284,12500271]),
  (12756031,[19,23,139],6,[9847810,10372177,633663]),
  (12802399,[29,457],3,[8097084,1558076]),
  (12858847,[13,2141],7,[10891713,3554182]),
  (12870259,[29,229],2,[3192242,3008002]),
  (12958999,[29,337],6,[8250722,3764826]),
  (13053191,[23,29,103],13,[4436911,3238808,2147355]),
  (13060867,[19,1259],2,[7528160,5499249]),
  (13123111,[13,19,23],6,[12197579,872959,5231553]),
  (13286131,[13,19,163],2,[2528018,3767064,2591634]),
  (13335631,[23,251],3,[10063321,814387]),
  (13357343,[23,29,31],10,[9513461,4567084,7603015]),
  (13414259,[17,31,89],2,[5036841,12248416,8743811]),
  (13482463,[23,821],3,[13050138,2638158]),
  (13549439,[29,1451],7,[13499099,7629629]),
  (13673731,[19,23,149],2,[10371962,503901,8928971]),
  (13734911,[23,449],7,[9402483,13632105]),
  (13759747,[13,29,79],3,[5931344,4130351,490596]),
  (13774931,[23,271],2,[6649563,6439094]),
  (13853243,[29,967],2,[1411893,10799077]),
  (13937587,[23,457],2,[9739586,3925140]),
  (14031767,[19,29,107],5,[11439367,728584,2020382]),
  (14133731,[29,163],2,[9047843,6063916]),
  (14201903,[17,23,127],7,[6214829,12929727,12117648]),
  (14368979,[19,29,59],2,[3166336,2046873,5362985]),
  (14373943,[23,557],5,[8848843,7709027]),
  (14398231,[23,271],3,[7600003,13625585]),
  (14457719,[29,31,43],19,[10755870,12581868,6509268]),
  (14556319,[19,29,37],3,[14243472,9613306,4743483]),
  (14655499,[19,29,31],3,[11223147,1350954,9349647]),
  (14695171,[19,29,127],3,[5445427,7045100,7020252]),
  (14726027,[23,29,83],2,[9409954,9477855,7597384]),
  (14738263,[19,23,73],3,[5950388,10491405,167932]),
  (14750867,[23,1451],2,[6527358,11756648]),
  (14763379,[23,29,31],11,[8816253,2258866,8003880]),
  (14772083,[19,1759],2,[3948706,12628033]),
  (14785079,[31,163],7,[11486867,13166652]),
  (14791531,[17,23,97],3,[14357043,8753123,10284213]),
  (14804791,[13,17,29],12,[12194632,1337372,2870188]),
  (15157507,[17,23,71],2,[959057,3215420,26368]),
  (15214291,[5573],2,[13145624]),
  (15222923,[17,31,101],2,[2592464,14916126,7274664]),
  (15229831,[19,347],17,[5081956,10450793]),
  (15276647,[23,227],7,[11839870,5025391])
]

private def pchunk21 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (15294311,[29,2293],7,[11489338,3834148]),
  (15325591,[19,23,167],13,[1525078,8434292,13993042]),
  (15372787,[19,23,41],11,[10163970,12850825,10530363]),
  (15397411,[19,227],2,[13820620,4506239]),
  (15564011,[17,29,41],2,[8641150,111798,11078317]),
  (15568411,[13,19,191],10,[14780301,1685408,6944199]),
  (15584479,[17,23,73],6,[1887335,3494052,10567004]),
  (15640171,[17,337],10,[9034628,14072728]),
  (15650779,[17,29,37],2,[2814583,10575504,4123324]),
  (15697991,[19,29,37],7,[15084084,10912440,12611151]),
  (15815203,[11927],2,[660584]),
  (15852271,[19,29,137],3,[10494471,14960445,9458764]),
  (15956711,[17,23,53],14,[2519912,10829977,7955800]),
  (15984511,[29,967],3,[15642859,10607644]),
  (16057471,[13,19,197],3,[14021850,14571423,4947774]),
  (16094711,[23,29,127],19,[5481511,12734165,11764255]),
  (16104271,[17,347],7,[1961357,8199667]),
  (16262291,[31,251],10,[7461177,8926846]),
  (16304471,[19,23,41],14,[5623432,9627332,6943025]),
  (16309411,[19,31,71],2,[4290116,14101365,13639006]),
  (16340039,[19,31,97],11,[3322845,8428160,4500318]),
  (16419859,[17,29,61],3,[6180577,10351526,15718651]),
  (16432571,[21341],6,[10601504]),
  (16480283,[23,31,127],2,[8016592,15911040,14514773]),
  (16500247,[23,29,31],3,[14141973,14292316,16442127]),
  (16535663,[17,19,179],7,[5744160,7420558,4967275]),
  (16546531,[13,19,29],7,[5304056,10647023,952897]),
  (16730143,[17,31,37],3,[752569,12365053,7127407]),
  (16757203,[19,23,83],7,[9867885,14698376,3361230]),
  (16848191,[31,139],19,[9498321,3973912]),
  (17007167,[23,29,61],5,[5229579,9639754,8430441]),
  (17044483,[19,31,53],28,[12379661,11373407,7734540]),
  (17044711,[19,1759],3,[5948379,7925720]),
  (17160991,[17,19,23],15,[12996815,10908837,3843262]),
  (17175203,[19,2417],2,[8457174,12137]),
  (17251811,[29,31,101],2,[14823934,10137271,5931871]),
  (17620807,[23,29,37],3,[15653971,8141087,8938677]),
  (17716711,[37,1451],3,[9588227,13958167]),
  (17740867,[23,29,31],2,[1175310,6863462,7470211]),
  (17998207,[37,251],5,[4619694,6785264]),
  (18269131,[23,29,83],2,[13164493,10864847,1898486]),
  (18622319,[19,23,149],7,[1382323,10639291,5939392]),
  (18636619,[13,29,107],3,[13777071,10364838,14343931]),
  (18639787,[37,449],2,[4281808,17120721]),
  (18665791,[19,229],7,[14471051,12385234]),
  (18853511,[19,449],29,[9182272,12406062]),
  (18888871,[13,17,37],6,[18026639,7190472,11083153]),
  (18919811,[17,1223],2,[6494348,913522]),
  (19111639,[17,29,71],7,[2486834,11337489,6945948]),
  (19164883,[19,29,31],2,[3541199,9347648,6263137])
]

private def pchunk22 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (19291091,[17,29,43],2,[10132535,14718366,4950293]),
  (19432327,[37,271],3,[755769,10581263]),
  (19463791,[34147],3,[16148567]),
  (19482919,[17,2099],7,[249674,18947851]),
  (19724387,[23,2293],2,[14525820,12936041]),
  (19831631,[19,31,37],7,[15811099,3257804,13742437]),
  (19902683,[31,821],2,[11661715,16996843]),
  (20030011,[13,23,29],3,[17716155,14499917,6956897]),
  (20056691,[29,31,97],2,[5457818,8981807,10519371]),
  (20070031,[23,29,59],7,[18461753,9954327,2636727]),
  (20119331,[17,29,53],18,[17667151,15748402,7368390]),
  (20292119,[23,337],7,[7489959,13397870]),
  (20509787,[29,31,61],2,[12048161,18938262,18020729]),
  (20559787,[13873],5,[18944476]),
  (20656991,[29,163],11,[8392524,20324205]),
  (20661631,[17,29,127],6,[15982725,14851253,6951259]),
  (20750371,[23,29,61],2,[19300586,3514781,3187531]),
  (20920847,[31,863],5,[16856471,2870410]),
  (21052039,[23,31,37],3,[20288486,7708326,17760941]),
  (21242131,[31,251],2,[1076920,602867]),
  (21375971,[17,23,71],7,[20703210,8059985,734856]),
  (21485543,[23,31,61],5,[7708454,15962689,13253690]),
  (21675239,[19,29,89],11,[17088798,5369188,10343850]),
  (21822907,[23,29,41],3,[3640026,9193479,20543425]),
  (22120099,[13,29,127],2,[6227536,20837943,4652957]),
  (22136687,[17,29,157],5,[2130262,21376946,6625114]),
  (22457579,[17,31,149],6,[14428041,18602623,17351255]),
  (22671331,[23,29,103],10,[4327294,1165171,12283591]),
  (22717883,[19,23,139],2,[14275746,20417899,4427029]),
  (22924331,[17,23,41],6,[259990,20201226,12680270]),
  (23025311,[17,1759],7,[7073296,17531377]),
  (23166071,[29,37,127],11,[64700,22264705,1038143]),
  (23381359,[13,17,229],19,[8918063,1355735,7300837]),
  (23393371,[13,19,41],3,[16395803,10393994,8653918]),
  (23415107,[19,31,139],2,[19605691,706099,11375034]),
  (23498411,[29,271],6,[4712623,1867589]),
  (23787583,[19,2293],3,[22672901,21539769]),
  (23871563,[19,23,191],2,[11500321,20385570,15259459]),
  (23956843,[17,29,89],2,[6877535,7133906,19148241]),
  (24152071,[23,29,71],11,[5506471,10723431,19347689]),
  (24260531,[19,29,37],2,[20134960,16223479,869509]),
  (24396191,[17,19,83],7,[2435380,10401539,21065588]),
  (24425831,[19,29,31],17,[12430348,1550130,6756560]),
  (24551231,[19,691],11,[13667280,19169196]),
  (24581327,[31,271],5,[23376244,3327615]),
  (24597743,[19,29,101],14,[2299775,23325190,975269]),
  (24654631,[13,821],3,[16174381,7526096]),
  (24869671,[23,271],7,[14967772,2720882]),
  (25073959,[19,2417],6,[4974854,21578270]),
  (25555531,[13,23,37],2,[15497081,8370395,13261271])
]

private def pchunk23 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (25571911,[17,19,29],3,[15636143,21322834,14320349]),
  (25617131,[17,19,103],2,[11698585,16131008,23370548]),
  (26105507,[23,251],6,[8712206,9742865]),
  (26171399,[19,29,127],7,[1227381,12222255,23410797]),
  (26193091,[17,23,29],10,[6231969,3893217,13606243]),
  (26378459,[31,863],2,[5558204,13805429]),
  (26512487,[17,19,41],7,[17293396,6151009,21744920]),
  (26746931,[37,449],2,[3914770,24877745]),
  (26795231,[17,23,89],7,[11546857,23868441,6256115]),
  (26802959,[23,337],7,[4284318,16199977]),
  (26839363,[19,1259],2,[3273729,3914089]),
  (26952311,[17,29,71],11,[17315027,3837063,21424728]),
  (26996971,[13,29,31],23,[25486859,5317428,16755562]),
  (27033163,[19,29,37],2,[1409973,22241093,21661940]),
  (27095179,[19,31,41],2,[2175709,25961869,25571112]),
  (27165623,[37,1451],5,[2382612,3416937]),
  (27291031,[19,29,127],12,[9962911,5427073,4170687]),
  (27659479,[19,23,137],3,[13276615,1523950,9900005]),
  (27689839,[23,29,37],3,[11331479,1451795,27566240]),
  (27757091,[31,229],6,[3041349,4858282]),
  (27999511,[17,23,31],7,[2599041,15604475,799165]),
  (28210099,[23,29,53],3,[7786806,12785403,25794789]),
  (28234111,[23,29,83],6,[15068233,5203860,23468326]),
  (28234571,[19,23,71],2,[3873871,24466814,19778598]),
  (28318291,[13,23,41],10,[12080987,8687834,28301555]),
  (28410199,[31,229],3,[8768221,298527]),
  (28467011,[17,1171],2,[28335652,13783260]),
  (28556023,[31,821],5,[21707497,27516771]),
  (28717019,[23,29,103],2,[24953325,28411158,6519044]),
  (28787903,[31,191],7,[18807490,10669645]),
  (29021171,[29,229],2,[26739924,1371007]),
  (29298127,[34147],6,[28495823]),
  (30323203,[19,37,79],2,[8271660,28718025,29506281]),
  (30392363,[17,19,47],2,[21867104,27730446,14956746]),
  (30408071,[17,23,101],7,[7962722,5273417,6250161]),
  (30814711,[23,37,71],3,[21716083,30132082,29796510]),
  (30998311,[19,457],6,[2017643,19383423]),
  (31293571,[19,23,31],2,[24186419,31283587,14656193]),
  (31326439,[29,1259],3,[25166559,23975022]),
  (31568083,[17,19,179],7,[14858173,10591459,15977855]),
  (31586171,[17,19,127],6,[3260186,13398943,28384113]),
  (31829747,[23,31,101],2,[5555250,14103618,20990169]),
  (32069311,[17,691],6,[31518682,3336029]),
  (32471531,[17,2099],2,[15439861,15879408]),
  (32613923,[29,31,97],2,[28208412,12345851,10250092]),
  (32639531,[19,23,97],7,[6674639,12787517,32471571]),
  (33418771,[17,23,37],7,[17683790,9256029,2891882]),
  (33471439,[13,5573],3,[9117350,25305947]),
  (33504791,[19,23,41],13,[27578354,11561509,11011362]),
  (33517303,[17,23,157],10,[23271457,15187474,22154428])
]

private def pchunk24 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (33620803,[31,271],2,[26031151,16547775]),
  (33649571,[31,197],2,[16454290,5877229]),
  (33785291,[17,29,89],7,[12940312,19300018,19212982]),
  (34272239,[17,19,53],7,[6852386,15047032,15546857]),
  (34343831,[29,271],11,[26178173,21774538]),
  (34574567,[19,23,179],10,[23049806,4947028,8858861]),
  (34597291,[19,23,29],2,[11470031,27396420,7301238]),
  (34998071,[31,229],11,[14301393,7873172]),
  (35037511,[23,29,103],3,[11180197,5350871,6838190]),
  (35360711,[19,2417],7,[26949852,30749550]),
  (35384119,[19,29,139],3,[4671597,4754827,18071471]),
  (35547331,[29,449],2,[17020071,3138882]),
  (35652163,[17,23,167],12,[27583906,35618631,18144627]),
  (35713159,[23,1171],3,[26398458,28490725]),
  (35877931,[23,29,163],10,[19094435,29431106,8158808]),
  (36153391,[17,19,41],6,[3763607,2655258,29966977]),
  (36287759,[19,29,149],7,[23186726,14290146,21327784]),
  (36312079,[23,1259],3,[9828961,3835373]),
  (36347039,[23,457],7,[34947649,16520972]),
  (36369763,[19,23,97],2,[15501873,22010824,34723795]),
  (36606571,[13,23,53],10,[13898583,1225692,31741624]),
  (36777047,[29,1451],5,[24188400,24672897]),
  (37025171,[23,29,61],2,[17739430,9980328,24849538]),
  (37066019,[23,31,139],6,[26690881,9279870,19252603]),
  (37185019,[29,967],2,[28403758,20828127]),
  (37250071,[19,457],3,[12439354,3395075]),
  (37807771,[13,1259],15,[24927867,10303397]),
  (38119511,[19,23,61],11,[7231150,8478920,21907032]),
  (38279671,[8923],3,[36595206]),
  (38340611,[17,29,101],2,[6555014,20577855,33201629]),
  (38396983,[23,1259],3,[19307743,19684166]),
  (38575967,[31,229],5,[19816717,30537596]),
  (38619439,[19,23,103],3,[26475115,3091420,12670021]),
  (38838031,[17,23,43],7,[17638918,35566644,4648466]),
  (38948339,[23,31,191],6,[4461141,24365469,32134979]),
  (38994271,[29,337],6,[20647724,52605]),
  (39047471,[17,19,157],7,[5614582,5375346,3670411]),
  (39210263,[19,23,29],5,[28999086,7375948,33180202]),
  (39544891,[17,19,53],3,[36981441,30615763,19195376]),
  (39647947,[31,863],2,[24687644,37975627]),
  (39698231,[17,23,71],11,[314394,29602284,34465713]),
  (39729787,[37,251],3,[24443737,25322461]),
  (39893731,[19,23,179],2,[26418120,10014741,8250530]),
  (40510471,[13,19,71],11,[20159402,38516934,36197344]),
  (40584191,[37,251],7,[17052291,30459337]),
  (40752911,[19,31,37],11,[39897957,3943575,38496580]),
  (41416931,[31,271],2,[9658691,32578739]),
  (42041011,[23,29,191],12,[12323747,36812753,5328394]),
  (42330443,[19,23,37],2,[34802081,23027197,19122612]),
  (42584587,[29,1171],2,[8664415,27217360])
]

private def pchunk25 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (42709759,[19,23,179],6,[11207893,28090819,31595195]),
  (42820339,[34147],19,[10765897]),
  (42895507,[37,271],2,[15614425,34987816]),
  (43201591,[23,29,127],11,[43183193,36114103,12154663]),
  (43311071,[19,23,53],11,[33512666,29468196,40344446]),
  (43465907,[23,31,163],5,[936903,20759822,25586084]),
  (43651411,[31,251],3,[15015201,7581740]),
  (43764631,[17,23,41],7,[29384009,2961253,43154150]),
  (44154067,[23,29,59],2,[8015348,39761752,30437279]),
  (44291699,[19,23,271],2,[37959478,3744477,5387572]),
  (44803331,[17,19,97],11,[23004657,2763649,29247938]),
  (45278923,[34147],3,[16392406]),
  (45606271,[29,31,89],14,[20621918,20610539,12624081]),
  (45618431,[19,23,73],19,[16887498,39277823,2621214]),
  (45911867,[17,19,71],7,[13720456,19000787,19272863]),
  (46208891,[17,29,103],2,[17889047,39921286,27636798]),
  (46221187,[29,31,41],12,[3195002,30198697,15149467]),
  (46483691,[23,967],2,[45086766,40236516]),
  (46520399,[23,31,101],7,[24068692,624383,36747888]),
  (46631131,[19,29,31],3,[7506046,32881025,14486504]),
  (46772111,[19,23,139],11,[23950973,42953490,45691490]),
  (46800491,[29,863],2,[12747900,18473857]),
  (46920919,[19,31,71],3,[19025252,42707738,30370636]),
  (47093971,[19,29,37],2,[41876777,44678524,17415325]),
  (47357311,[13,19,83],3,[16214425,20504024,33706505]),
  (47361491,[19,31,43],6,[7213503,23201139,42995346]),
  (47560459,[19,23,97],3,[8763632,3186158,37410145]),
  (47763871,[23,29,31],6,[1099222,16682908,22338698]),
  (47793019,[17,19,271],2,[1370894,1629735,11623265]),
  (47827903,[23,29,37],5,[41618323,13335004,15602313]),
  (47870131,[17,23,53],2,[13634905,12771463,39796981]),
  (48054683,[23,29,163],6,[18791865,42228831,12921271]),
  (48362791,[19,23,31],12,[35194248,11885866,12417473]),
  (48427391,[19,29,47],11,[44520616,20860332,11735768]),
  (48446971,[23,491],10,[18888693,12070270]),
  (48475879,[29,31,43],3,[19523878,36215215,36561125]),
  (48913411,[19,23,41],3,[14769215,48668071,6982694]),
  (48958859,[23,31,139],2,[39443070,8553711,16938532]),
  (49297711,[21341],6,[9616374]),
  (49407359,[23,29,37],14,[42341169,35334999,21208701]),
  (50405191,[23,29,229],15,[48773171,1087900,40484506]),
  (51259183,[29,31,43],3,[18061472,19672503,45243152]),
  (51269791,[17,19,37],3,[48890680,3816842,42280158]),
  (51874447,[19,29,71],7,[28189096,49403129,43612782]),
  (51953791,[29,449],15,[47077858,11572705]),
  (51999091,[17,23,31],3,[45583196,47521338,29410618]),
  (52752019,[23,31,59],10,[38381731,43570205,9636219]),
  (52985263,[29,31,47],3,[41872416,29700566,15344060]),
  (53232271,[17,31,37],3,[35336864,41660164,15203868]),
  (53373167,[19,29,37],5,[26222063,33659215,14012370])
]

private def pchunk26 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (53501911,[19,23,53],7,[34694186,30777046,22800210]),
  (53671619,[17,19,83],2,[34947170,2779450,20080156]),
  (54540223,[23,31,61],5,[31157505,32763085,34679419]),
  (54765283,[29,31,71],5,[22088943,35288527,36971491]),
  (54804839,[29,31,163],13,[50222142,6133722,26292680]),
  (55435199,[19,23,41],7,[53692134,22268704,53243702]),
  (55656511,[19,29,37],11,[11063933,27543850,14955450]),
  (55780843,[23,31,59],2,[45704115,43770732,47141946]),
  (55785731,[13,5573],2,[35709386,43814967]),
  (56027479,[29,31,47],3,[20969236,1797392,15772539]),
  (56258203,[17,19,29],3,[17488370,29383788,24264750]),
  (56289971,[23,1171],2,[37733756,47827389]),
  (56561891,[17,29,149],6,[44980100,39215851,38972434]),
  (57054427,[29,2293],2,[23653298,13954412]),
  (57504371,[17,23,191],2,[29513087,56507347,15359833]),
  (58020491,[19,23,71],6,[22085223,35670360,51627445]),
  (58116631,[19,23,31],21,[38709159,6580691,28069418]),
  (58464407,[19,29,53],7,[45119012,38118020,39325112]),
  (58911971,[19,23,61],6,[13882802,16829179,11384714]),
  (59121547,[23,29,79],11,[54616163,37823356,20249704]),
  (59361667,[23,29,163],2,[28497845,47155245,32805578]),
  (60138079,[17,19,31],6,[40933835,42343988,41752774]),
  (60834467,[19,1223],2,[42704391,19471361]),
  (60927491,[19,1451],2,[14070127,51393970]),
  (60940111,[23,31,37],13,[52565698,40413961,7851989]),
  (61050991,[13,19,107],6,[57621151,41388211,3492842]),
  (61641763,[17,29,229],2,[47095774,4663151,55319895]),
  (62427199,[29,821],3,[40522061,33056863]),
  (62909419,[17,19,227],2,[30081387,37533671,32371364]),
  (63171571,[23,29,41],2,[49560740,17294478,31366763]),
  (63179923,[29,31,53],2,[57419545,59603859,28856735]),
  (63394871,[17,29,167],7,[38853567,32531850,34320356]),
  (63684391,[19,1451],11,[2740014,60066894]),
  (63763591,[31,271],3,[40042851,51898894]),
  (64021387,[29,31,83],3,[9891327,44280610,24211397]),
  (64077311,[23,31,43],7,[38871986,46341088,28069957]),
  (64202711,[17,19,139],11,[28953669,34027828,27582260]),
  (64294231,[13,2141],15,[37109743,38171423]),
  (64365731,[19,23,103],10,[1684146,42148078,37697127]),
  (65934331,[17,23,73],11,[15032893,9735388,50879087]),
  (66134707,[23,2293],2,[50160340,39067651]),
  (66919711,[19,821],6,[62857521,54681192]),
  (67013491,[23,29,197],2,[37816165,17972290,62556186]),
  (67427543,[19,31,37],5,[39497923,60389293,65481302]),
  (67619371,[17,31,47],10,[41565330,48438782,33844880]),
  (67792363,[23,37,71],2,[19782532,14287610,56241443]),
  (68153647,[19,23,139],3,[30620498,63291190,23061998]),
  (68196283,[19,457],2,[51636930,40835230]),
  (68393891,[13873],2,[22368245]),
  (68768107,[29,31,61],2,[6073344,7297636,26293549])
]

private def pchunk27 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (70233767,[23,29,163],5,[7784512,22313872,16800225]),
  (70698811,[19,29,47],3,[14895134,53345389,63504200]),
  (71227771,[29,31,139],2,[18797788,32525844,13601026]),
  (71437367,[17,2099],5,[39910424,1341295]),
  (71672371,[19,23,71],3,[45742162,19818286,14500792]),
  (71944783,[17,23,337],5,[35732540,21833046,38448315]),
  (72080023,[29,31,83],5,[12027984,8663825,6373911]),
  (72374611,[17,19,97],2,[58660960,7550723,70197097]),
  (72582511,[13,2417],6,[47972131,57796335]),
  (72592279,[23,29,97],7,[59523860,23354970,14670023]),
  (72798727,[17,23,31],3,[51491048,11335765,28661462]),
  (73188571,[17,19,83],12,[14942540,38639171,40915514]),
  (73645027,[19,31,229],7,[57653146,58161093,23726546]),
  (73816891,[23,29,31],3,[5372308,34192994,2284648]),
  (73883591,[23,29,53],13,[5066513,68617461,38405819]),
  (74872591,[23,491],3,[13662657,54900398]),
  (74966431,[17,23,83],3,[62284280,14372614,11478538]),
  (76251631,[17,31,53],7,[32376934,53027275,46223105]),
  (76863931,[19,23,41],3,[36169640,54987462,46491819]),
  (77202511,[19,1759],7,[72576996,41486206]),
  (77267191,[13,31,83],3,[75900274,9518057,33266026]),
  (78613679,[19,23,37],11,[73499581,16021166,63458880]),
  (78668143,[31,37,71],3,[18284064,4449388,22685249]),
  (78820171,[19,967],3,[62648553,53560323]),
  (79197511,[23,863],3,[61140251,38733026]),
  (79724191,[19,29,53],19,[63185528,32534137,43645458]),
  (81363283,[19,23,31],2,[65995924,41115672,37497454]),
  (81660811,[23,29,53],7,[69401296,81485268,12728576]),
  (81884923,[29,37,79],2,[11524668,61511239,18972675]),
  (82260179,[17,2417],10,[75074895,33726088]),
  (82852771,[13,31,89],2,[54973288,46919064,40554564]),
  (83047823,[19,29,31],15,[77335373,57480851,75175543]),
  (83397679,[23,29,229],14,[37717993,16780974,56317530]),
  (83815271,[17,19,337],19,[1546812,56827202,45625098]),
  (84021991,[19,23,29],3,[43253570,73224630,42225755]),
  (84305167,[23,37,79],7,[61628499,19180009,9317194]),
  (84703711,[19,23,71],3,[32397640,36871817,9315957]),
  (84728183,[23,1259],5,[47282297,35146793]),
  (84883891,[17,31,59],11,[3794181,26378785,51434130]),
  (85112743,[19,23,227],3,[70447998,68537384,68417273]),
  (85255171,[13,17,167],2,[60144511,35233207,54911958]),
  (85397971,[19,1259],7,[60658954,46502992]),
  (85533631,[17,19,97],3,[84836469,28538069,30316995]),
  (85575811,[29,31,167],2,[64522350,80817078,11621752]),
  (86726147,[23,449],5,[72511473,79572360]),
  (88175023,[29,2293],6,[44587022,37893493]),
  (88892831,[19,29,73],11,[13949249,24215220,17904620]),
  (89816611,[19,23,31],2,[84961829,89140942,13102840]),
  (90300211,[13,31,97],3,[52163990,4810552,88129818]),
  (90354083,[19,29,53],2,[29907342,74097789,63872088])
]

private def pchunk28 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (90417391,[19,31,43],3,[16556707,45012060,56164996]),
  (90900371,[23,31,61],2,[41806357,90417567,53958332]),
  (91188791,[19,23,271],13,[49112871,46469840,5916620]),
  (91225499,[23,31,37],2,[17124647,5649531,89139750]),
  (91702931,[19,29,89],10,[9045205,13638142,33521216]),
  (91707487,[23,31,97],3,[76218259,36355446,7426990]),
  (92789503,[19,29,127],5,[82175642,24926377,22281199]),
  (93383291,[13,19,491],2,[91952253,19810577,58682422]),
  (93394159,[17,19,337],11,[47942203,24062077,74914438]),
  (93491971,[19,31,37],12,[90521881,82721189,37845698]),
  (93569719,[29,31,83],3,[20315615,38791534,66424679]),
  (94175819,[29,457],2,[15524665,84970806]),
  (94351531,[17,19,107],12,[60237583,59862444,28033633]),
  (95452163,[23,31,271],2,[74197727,18112674,21986567]),
  (95489239,[23,31,101],6,[34577976,58290514,42092050]),
  (95708471,[17,31,127],29,[5725107,24553204,8617802]),
  (95824411,[19,29,31],12,[16372041,35106034,68515626]),
  (96165499,[17,19,347],10,[1293412,55021343,30238061]),
  (98053187,[23,31,47],5,[83520905,83664783,69222282]),
  (98110871,[19,23,157],11,[47191185,25063294,53296736]),
  (98507839,[29,37,107],3,[47495431,43411050,24862050]),
  (98693323,[23,29,271],3,[76951474,40721256,39991126]),
  (98828311,[19,31,47],12,[8338445,27433511,68736870]),
  (98976131,[23,29,71],2,[7541204,33640465,87775087]),
  (99360691,[19,23,53],2,[35738723,46096688,46912223]),
  (99474311,[19,23,103],23,[74919789,69941194,41628492]),
  (100514371,[19,23,41],2,[28964449,96468316,40376812]),
  (101610367,[19,23,271],11,[58133579,80605981,97714677]),
  (101993711,[17,19,347],7,[57140060,51254988,62316124]),
  (102610223,[23,821],10,[86109616,76113802]),
  (103540711,[17,23,97],3,[25994843,87742859,72191031]),
  (103599211,[19,31,41],3,[80554163,76226045,63385035]),
  (104763023,[29,863],7,[87833488,26939851]),
  (105260191,[23,31,37],3,[43054654,67453741,104976752]),
  (105417511,[19,23,43],15,[21775565,37877758,25376273]),
  (105772811,[17,19,229],2,[1379776,84235194,8793666]),
  (105872911,[23,29,37],6,[607006,8953220,7251443]),
  (105935831,[19,557],7,[66557384,103408812]),
  (106082131,[19,2417],2,[56134071,94604957]),
  (106297819,[29,37,79],2,[68891161,83139472,105817043]),
  (106398139,[19,23,31],3,[56565543,83101268,11323835]),
  (107216539,[29,31,139],3,[21195750,14471557,487050]),
  (107439491,[29,31,37],10,[17814495,28359762,33657966]),
  (107586779,[23,557],2,[28352864,89531741]),
  (108806699,[17,23,139],6,[32178845,11109857,47543901]),
  (109394671,[23,29,71],3,[22471337,8715754,21343582]),
  (109429171,[23,491],2,[50582150,81257552]),
  (110224511,[23,2293],11,[84519256,11176373]),
  (110363287,[19,31,167],5,[34607176,73839493,99183195]),
  (112401043,[29,37,79],2,[63106199,100057262,49050266])
]

private def pchunk29 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (112858747,[19,23,43],5,[55811282,92218895,20686152]),
  (113861947,[29,31,101],3,[82402075,39496542,99593589]),
  (114183731,[23,29,53],2,[76760942,58932045,21740256]),
  (114456343,[17,19,59],3,[26405440,64147654,79195546]),
  (114875671,[29,1451],6,[43624097,29455200]),
  (115721971,[19,23,97],3,[104975055,14282002,24311652]),
  (116939131,[23,31,71],3,[89560300,62188392,3226999]),
  (117616711,[23,37,271],3,[65461156,16849492,89545041]),
  (118228111,[13,31,127],3,[29310385,87827584,32470940]),
  (119335547,[13873],2,[52017499]),
  (119629511,[17,19,37],7,[77952275,60911222,7635098]),
  (120712327,[29,31,139],6,[77106665,15760993,110680649]),
  (122347811,[23,29,83],2,[6238828,116231406,111220422]),
  (122444323,[19,29,37],3,[38575309,67309150,74935675]),
  (122547911,[29,967],13,[57555404,28702919]),
  (122568811,[17,19,139],29,[60421925,62112838,54125611]),
  (123633511,[13,23,179],6,[69027765,651614,54326331]),
  (124138591,[23,557],12,[39622563,42979359]),
  (124186063,[23,29,31],3,[123110156,34128406,103972788]),
  (124851091,[19,29,83],10,[14863383,47435468,123267033]),
  (126650239,[17,19,457],3,[37935523,105600812,83285434]),
  (126845863,[19,31,251],3,[15571798,47746881,104734541]),
  (129399271,[13,31,139],3,[10686139,76968163,32173075]),
  (130150879,[17,8923],11,[26429597,43207691]),
  (133920931,[19,31,53],3,[61151802,7568112,85977650]),
  (135496411,[29,1171],2,[42008927,93481208]),
  (135605471,[19,23,31],7,[118065459,10131215,76750526]),
  (136246531,[34147],2,[93035978]),
  (138449191,[23,29,37],3,[103637598,19873502,130884546]),
  (139554871,[17,31,97],3,[123274853,997958,98806398]),
  (139561423,[19,1223],5,[94818524,25379397]),
  (140508611,[23,37,79],2,[82990408,57276366,107617147]),
  (140720119,[19,23,41],3,[110232692,108459319,119885544]),
  (140870263,[23,31,149],5,[83183761,119042259,52429172]),
  (141803971,[17,23,157],11,[46853385,74209704,119591558]),
  (142939343,[34147],5,[68939327]),
  (143376091,[19,1759],2,[62541488,135291394]),
  (143933323,[19,29,197],2,[132798197,106265748,83044314]),
  (144487591,[19,31,37],6,[88392915,4621379,45833141]),
  (144546491,[23,31,97],2,[38623414,1777034,53814518]),
  (144672347,[19,23,107],5,[102917407,14366571,109008359]),
  (145309711,[17,31,101],6,[64764315,21308581,129114098]),
  (145910311,[19,29,97],23,[29921123,104673332,142205281]),
  (146788643,[17,19,227],2,[101499778,134118338,109428704]),
  (147944603,[29,449],2,[72186947,104974987]),
  (148400831,[29,1171],13,[32063175,86267688]),
  (149454691,[23,29,97],2,[2938727,31016401,134307828]),
  (151188311,[17,29,337],7,[19023126,24158831,125421834]),
  (151336483,[19,31,229],2,[13291680,134263556,16053162]),
  (151741591,[13,31,163],3,[120403057,110940705,140200812])
]

private def pchunk30 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (151927231,[19,29,101],6,[47575743,121268389,26247594]),
  (152835047,[29,1259],5,[151578663,140566849]),
  (155534191,[19,2293],6,[87707269,2584842]),
  (160119499,[19,29,37],11,[9912223,119112343,115085600]),
  (163416683,[19,29,61],2,[59678601,119013408,102743522]),
  (163442371,[19,23,137],3,[2883854,43324194,108278539]),
  (166732567,[17,23,71],10,[25229956,70727381,105819153]),
  (166955471,[19,37,127],11,[163916276,77042612,43008540]),
  (167357191,[13,5573],12,[31492488,148961790]),
  (167695991,[17,23,557],7,[62729156,64202570,11363476]),
  (168887759,[37,449],31,[42482467,91128356]),
  (168959363,[19,31,59],5,[120884971,23648320,4404208]),
  (171081499,[29,31,197],3,[68823918,15480610,41525130]),
  (171350323,[19,23,457],5,[33234549,33013027,166914634]),
  (173645447,[23,29,31],10,[164785668,55118938,88639306]),
  (174418063,[19,23,43],3,[4564930,70610875,156049945]),
  (176366807,[23,29,101],7,[97323226,147837677,172905909]),
  (177619027,[29,31,149],2,[138660770,164137141,118895877]),
  (179092519,[19,31,271],6,[13807121,31224,71852379]),
  (179597419,[17,1759],2,[1457347,111609216]),
  (179618363,[19,23,157],2,[132973864,90187831,6044834]),
  (180578659,[23,31,191],2,[172284972,65641614,175269383]),
  (181348883,[23,1451],6,[166331074,165133303]),
  (181502707,[23,29,31],3,[99586005,89750090,86395992]),
  (183199787,[19,29,127],2,[180540498,132595854,120024880]),
  (184238419,[23,863],2,[33161471,28456803]),
  (187142971,[19,31,89],3,[14665395,52295153,14699855]),
  (188266783,[29,31,167],5,[175815649,17305960,145213227]),
  (189251591,[23,31,127],7,[29546468,166044546,159839685]),
  (190111531,[29,31,53],2,[174652963,145190999,36053409]),
  (190982111,[23,29,137],17,[157580944,2853220,79495019]),
  (191069971,[17,23,179],2,[79458353,14384493,24580055]),
  (191180471,[19,29,157],22,[33622400,177740389,92017557]),
  (191742491,[23,29,89],6,[63847279,112920169,29942236]),
  (195255971,[19,23,491],2,[129049373,76417040,182710008]),
  (195677791,[23,29,127],6,[12879011,64183951,137842917]),
  (197009671,[19,2417],6,[188774101,9258865]),
  (198744599,[29,13873],7,[45552677,104920009]),
  (199269071,[17,1171],7,[43773086,141115498]),
  (199273559,[29,967],7,[112364243,111235160]),
  (199980691,[17,31,139],2,[103607476,144827317,153312157]),
  (200178707,[23,29,97],5,[115247393,27700076,128150290]),
  (200360131,[23,29,31],15,[33440735,46448206,111295704]),
  (200510003,[19,29,139],2,[133302986,161009177,76098173]),
  (201929911,[17,19,229],19,[97970544,179466931,161062420]),
  (204548891,[23,29,337],7,[150703808,45550026,151303231]),
  (205028671,[17,23,227],11,[95892847,125144931,135332178]),
  (206440963,[23,967],2,[149123802,202763112]),
  (208911347,[34147],2,[129000554]),
  (209572091,[17,19,23,31],7,[143800499,208611316,97958594,131252723])
]

private def pchunk31 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (209689663,[19,29,41],5,[200735232,131588521,22607399]),
  (209725231,[19,31,83],3,[34022841,58141357,85924664]),
  (210710039,[23,31,101],7,[172414628,179106096,70509229]),
  (212375731,[19,31,101],10,[174822320,170737191,23994635]),
  (213182971,[13,31,229],2,[39683518,164817546,133118888]),
  (214312099,[17,2099],11,[162925149,159232583]),
  (216514871,[23,29,227],22,[143487804,172405714,93798475]),
  (216632263,[23,29,37],3,[105564494,44043639,169595301]),
  (216918131,[17,8923],6,[101165321,153058822]),
  (220995139,[29,821],3,[136001150,65179920]),
  (222087163,[29,31,197],3,[23718617,60949743,156933214]),
  (223277627,[19,2417],2,[200605779,147931343]),
  (223374299,[29,1259],10,[142111935,105085359]),
  (224386163,[17,19,347],6,[162259469,52809670,38915280]),
  (229320691,[29,13873],2,[27002232,212690866]),
  (231941711,[17,29,47],28,[231089456,116118832,218806476]),
  (233976679,[19,37,251],3,[176890742,122059451,129990385]),
  (234377131,[23,29,53],10,[161613885,58043237,88118951]),
  (234509731,[17,31,163],11,[30656277,28945518,20316969]),
  (234533531,[19,23,41],11,[47249834,91164700,60682038]),
  (237166931,[19,29,43],2,[177702158,134244910,149857124]),
  (238277747,[23,29,79],7,[138793057,47072479,148171106]),
  (239646431,[29,31,61],13,[105692916,128470057,233780678]),
  (239766143,[37,1451],7,[165524015,76635951]),
  (240264571,[17,31,167],2,[212076080,152072964,9812716]),
  (242301643,[23,31,271],3,[221616380,176250496,8556830]),
  (242677007,[19,37,71],5,[128074943,108122769,161976478]),
  (243686059,[19,23,71],7,[242868429,24234803,204207807]),
  (244197691,[19,29,79],11,[240147621,241526515,208319154]),
  (244868443,[23,31,37],5,[65083359,48964335,52922862]),
  (247178471,[23,821],14,[111931341,161753516]),
  (250134431,[19,23,37],7,[12989066,128058118,178500642]),
  (251145511,[23,29,163],3,[110775398,168235611,246217230]),
  (251204207,[23,29,53],7,[250377795,43592474,28973956]),
  (252511711,[19,23,103],12,[6815591,206449545,134576551]),
  (252620239,[19,37,271],6,[225017986,149545940,3084423]),
  (254184547,[23,1259],3,[124726101,167999736]),
  (256019947,[23,29,37],2,[71227836,123132807,123208555]),
  (257308591,[23,29,167],3,[115430277,25882191,72172841]),
  (257748811,[29,1171],19,[149409583,84219727]),
  (259462127,[23,31,139],5,[184959577,182394000,26958480]),
  (259823411,[23,863],2,[92763800,236519436]),
  (264073811,[23,31,37],7,[117262107,65741567,163236505]),
  (265323031,[29,2293],3,[155650828,183757053]),
  (266432783,[23,37,107],5,[129283516,184745170,258632265]),
  (266698147,[31,37,271],2,[220711181,72333719,208136486]),
  (267046711,[19,31,127],3,[172614599,40063490,125781457]),
  (268855511,[19,23,47],21,[28000732,140073626,41219056]),
  (270336067,[19,23,103],3,[7677608,141557613,195362169]),
  (270813271,[19,23,227],12,[208042216,174543979,59393350])
]

private def pchunk32 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (271062247,[19,29,53],3,[231990680,166439384,112827268]),
  (274793611,[17,31,191],3,[8440482,81964703,224607859]),
  (277385291,[23,29,457],2,[140580898,100814529,270534321]),
  (277918891,[23,29,43],3,[163727305,196453340,33509034]),
  (278108503,[31,37,251],3,[75874751,218375087,13489061]),
  (282186367,[19,31,61],6,[161866806,142914379,143032182]),
  (285270371,[19,31,37],6,[240358066,201515245,144212071]),
  (290591891,[29,2293],2,[288027670,272952177]),
  (291504347,[29,31,53],6,[203932640,212116017,249300523]),
  (291810247,[23,1223],7,[58592203,275397284]),
  (293566711,[29,863],7,[43505679,262807256]),
  (295332467,[19,23,139],2,[199378264,235599971,97753409]),
  (296105083,[19,23,73],3,[262309486,122859259,27432604]),
  (297364783,[19,29,37],3,[82496074,191676717,61884519]),
  (298993423,[29,821],3,[104798556,143817402]),
  (300690391,[13,17,19,31],7,[66697079,167615171,57164771,30655385]),
  (303531691,[23,29,197],2,[88370453,216165726,275084802]),
  (304261343,[23,31,163],5,[38126072,64852084,45018441]),
  (305981131,[17,19,347],3,[292668574,220037326,163321331]),
  (310041887,[19,23,271],5,[291787503,248894266,199988723]),
  (311805391,[29,1451],3,[212638755,179290516]),
  (313306771,[19,31,149],2,[23599108,157593680,16945570]),
  (315386891,[19,29,37],6,[221783351,220465668,157079160]),
  (317406211,[23,31,71],2,[104800641,180089024,58893303]),
  (317503187,[17,19,491],5,[142954936,116962989,158970266]),
  (319165991,[17,19,691],11,[36118304,131983942,210943115]),
  (321007091,[23,29,149],11,[12119313,227862883,293872221]),
  (323048111,[23,29,37],7,[321477791,6636183,295632226]),
  (329464591,[17,31,229],7,[235024054,82633134,47468201]),
  (330336623,[19,29,229],13,[189108695,5351487,304494819]),
  (332923207,[19,23,97],5,[106874192,165305545,96601819]),
  (334613891,[23,29,227],6,[23057361,309077090,12023279]),
  (334660811,[23,31,251],2,[274519091,265343854,16266995]),
  (335576671,[19,23,179],3,[28666560,54458774,22254620]),
  (337499471,[19,23,59],7,[314951722,224504309,165980537]),
  (338151659,[29,31,37],2,[267187987,257814912,114184267]),
  (338220331,[29,37,79],3,[86771297,109053132,157932491]),
  (340510171,[13,17,23,29],2,[156419916,9458616,96824144,77412003]),
  (341248931,[23,31,229],2,[294958260,93473668,327515966]),
  (342006919,[23,29,457],3,[262766194,138516405,57338564]),
  (348401747,[23,31,167],2,[3477265,257841875,8811142]),
  (350380031,[17,29,71],7,[115962931,3955844,322067979]),
  (358888531,[13,17,19,37],2,[156459201,8479278,227440316,323171697]),
  (362288011,[29,31,101],10,[309729046,149775744,126594414]),
  (362572783,[23,967],3,[75634292,153671637]),
  (363121123,[19,29,71],2,[94663394,241472888,352896589]),
  (366349831,[17,19,491],3,[57519795,55221613,109962928]),
  (367043431,[23,29,83],15,[365102016,192764224,189322530]),
  (369264127,[23,31,59],5,[244612592,70383001,180838063]),
  (370431791,[29,37,79],7,[359655669,135750102,135214839])
]

private def pchunk33 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (381077111,[29,31,97],14,[224591429,248509747,33338331]),
  (383054099,[23,29,127],6,[275025897,204725393,15132263]),
  (388638223,[29,13873],5,[129116723,322665290]),
  (390199811,[17,2293],2,[14755637,84854462]),
  (391582591,[19,23,251],11,[180296877,281261987,248537233]),
  (395923711,[17,19,449],7,[370564170,265704630,311159223]),
  (396388763,[23,29,227],5,[172819084,125357274,280401886]),
  (397687291,[13,17,19,41],11,[139142818,143586134,134730130,276388659]),
  (398883343,[23,29,41],5,[35376280,194211619,382953417]),
  (402581191,[29,31,59],11,[335017359,253412133,307613495]),
  (402632231,[19,29,73],7,[310732658,60401807,15050532]),
  (403784239,[19,31,47],11,[249105168,159676778,183856640]),
  (406816411,[13,19,23,31],2,[42649788,134743231,36115133,39509448]),
  (409599191,[17,29,83],11,[141877172,215538434,96324705]),
  (410368271,[19,29,337],19,[174947940,144065276,290860525]),
  (410988887,[23,31,197],7,[264630453,291666296,155392106]),
  (411870031,[19,31,163],15,[180768412,142477442,96876611]),
  (412766971,[17,23,457],2,[221745936,173247050,180192850]),
  (413404531,[23,31,251],11,[301729166,265032207,71396126]),
  (414116431,[17,8923],6,[274780775,36793005]),
  (420705031,[31,821],6,[13016441,358134553]),
  (421977271,[19,31,167],3,[361324843,173070674,157934593]),
  (423980987,[29,31,97],2,[202312488,397369206,123782310]),
  (426257287,[19,2417],3,[328542384,99407301]),
  (426693983,[19,31,149],5,[34540230,375777313,251039427]),
  (428274031,[29,1259],3,[47733641,290983554]),
  (434444011,[13,17,23,37],2,[53712491,258413706,396306397,68865593]),
  (435562271,[17,19,23,41],7,[150901888,290857745,77484264,247310595]),
  (436187599,[19,37,79],6,[356534669,64605608,264597920]),
  (437480891,[19,1759],7,[193902877,290416730]),
  (439208771,[17,29,89],6,[44898073,363049795,182886827]),
  (441356891,[19,23,457],2,[286986692,72912486,97791788]),
  (442227091,[31,863],2,[133621476,374769885]),
  (444245803,[17,19,229],2,[18582691,403780127,340790083]),
  (449244511,[23,29,157],3,[81519994,438070450,138505931]),
  (449418971,[17,19,139],10,[123839815,116132918,85216648]),
  (456258683,[29,31,59],2,[261703974,154108206,239494895]),
  (456506807,[29,31,83],5,[299394792,411525732,257223552]),
  (462942943,[23,2293],3,[448321472,381208896]),
  (467226607,[19,31,101],7,[289604321,280448496,341632320]),
  (473176471,[23,29,107],12,[248312932,319910138,248698871]),
  (478101599,[29,1451],19,[252312789,107175973]),
  (479152147,[23,37,449],11,[159633122,380393415,354054915]),
  (480598847,[29,37,107],5,[28534408,463374076,400525214]),
  (481716691,[19,37,251],3,[286096373,439426876,30540310]),
  (489523399,[23,2293],6,[483175434,125469342]),
  (491157031,[17,19,557],3,[440946097,465762111,429652302]),
  (495292799,[19,29,449],7,[82442113,235540334,8858591]),
  (495894491,[23,29,43],2,[11515355,471141617,184186339]),
  (500814731,[19,11927],7,[123248201,434618482])
]

private def pchunk34 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (507617111,[17,19,157],19,[405301966,303713060,239095221]),
  (509109371,[19,23,89],2,[258623643,66437096,241064102]),
  (511701191,[17,31,97],11,[20118272,384170967,142366624]),
  (515629687,[23,29,53],3,[171865720,2872266,322968078]),
  (519473263,[23,31,83],3,[77007025,66130997,65888535]),
  (524108131,[17,23,491],3,[177403222,520906245,290191522]),
  (525163003,[23,31,71],12,[41454168,25842596,130986802]),
  (525345731,[29,1171],2,[354966835,132711830]),
  (525723199,[17,19,271],6,[125225063,341460160,286027005]),
  (526106923,[23,29,37],3,[442106776,413850377,412409142]),
  (527222147,[29,31,61],2,[170196409,214956124,228127902]),
  (530896367,[17,19,821],10,[6302205,401342569,112490302]),
  (531125431,[23,29,127],3,[219142318,392897600,307823021]),
  (532734511,[23,37,271],3,[529695782,508847808,75313799]),
  (533472343,[29,13873],3,[154947480,254638362]),
  (536205671,[17,23,137],7,[236325998,26047710,269279150]),
  (542564419,[31,821],2,[109673401,177633747]),
  (543721291,[29,37,127],2,[432890125,134476123,314553062]),
  (545205571,[19,23,457],2,[212749670,344817859,387012489]),
  (546296323,[23,31,47],2,[368631388,46211467,487673461]),
  (546970139,[19,31,191],6,[475035487,307229742,303004929]),
  (549187211,[17,19,29,41],6,[107501405,491735822,377090324,67873090]),
  (551741191,[13,19,967],11,[431828193,41292960,101969410]),
  (555704059,[19,23,137],2,[227862379,385607013,45251945]),
  (556493471,[19,29,457],7,[26330048,60530981,80465777]),
  (558055499,[17,19,863],6,[482748127,40837351,59948871]),
  (558899311,[29,31,53],3,[323186923,214691506,225653204]),
  (559262159,[23,29,271],7,[452035191,354882547,552738892]),
  (560718887,[29,31,149],5,[191680280,50757301,330449461]),
  (564152447,[19,31,197],10,[376824944,433972436,520810910]),
  (568097531,[19,29,103],10,[123638216,545181858,37639470]),
  (590136163,[23,37,79],2,[372463193,39233590,372012404]),
  (593460583,[23,29,61],23,[258828596,162872794,500556470]),
  (598023791,[29,31,43],7,[542591789,527401260,563841652]),
  (598351027,[29,31,53],2,[156055746,322794842,248895310]),
  (599843947,[19,29,821],2,[295025693,91709457,110628365]),
  (599946491,[23,29,37],2,[587528162,512949597,497417409]),
  (604148359,[29,37,449],6,[349851724,238635182,401886876]),
  (607560383,[29,31,139],5,[129956683,380671741,204743608]),
  (608037431,[19,23,139],17,[523965342,328500773,435000075]),
  (609316891,[17,19,691],7,[274639235,140981479,240162443]),
  (614363443,[19,23,179],2,[461658039,23063348,416097144]),
  (616036279,[23,31,53],3,[44447327,485802177,187471871]),
  (619664519,[29,31,97],11,[159901642,269229599,187398944]),
  (635468263,[19,2293],3,[442713414,248938938]),
  (636828739,[19,23,157],22,[11409015,88403316,580429098]),
  (637365191,[23,29,73],11,[189248054,533253623,220594512]),
  (641952403,[23,31,97],2,[630000081,525389186,533080147]),
  (645846763,[23,29,863],2,[36868597,231756656,454921810]),
  (659230727,[19,29,457],5,[235614289,164428062,94341740])
]

private def pchunk35 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (662549603,[29,37,127],2,[261559011,151809176,171055990]),
  (663870299,[19,23,491],2,[602709429,444274884,277495042]),
  (664963331,[29,31,229],2,[204845783,573695597,221463984]),
  (666088879,[29,31,59],7,[451913236,536508125,524853241]),
  (668137471,[13,19,1171],3,[185264996,429339467,354529648]),
  (668297983,[23,29,47],5,[574754375,413795080,464209459]),
  (669832879,[19,2417],7,[104323472,174765393]),
  (670770871,[17,19,29,31],7,[348871834,593159460,68049836,306123504]),
  (684765511,[19,31,271],3,[446401730,223470532,61782950]),
  (685118911,[29,31,191],3,[99146725,461811098,513408945]),
  (685971859,[29,1451],3,[635397666,616780167]),
  (688677991,[13,17,19,71],3,[14045275,357869476,446459747,578323803]),
  (692832911,[23,29,71],7,[238073844,626739340,232294727]),
  (706215599,[23,29,149],11,[84488933,547048992,475160130]),
  (706640971,[29,31,197],2,[307208346,171693243,376375713]),
  (709022887,[23,31,61],5,[430222624,586462179,342479623]),
  (714403691,[23,29,107],2,[88387598,243700802,346065819]),
  (716245531,[13,17,23,61],3,[551111746,405439511,311671805,72566820]),
  (716771771,[19,23,31,37],2,[205043596,395931729,450314111,432840675]),
  (731769611,[19,23,1171],2,[506783794,660030910,186531123]),
  (734057743,[23,31,821],3,[569497444,678267995,378158202]),
  (740382007,[23,29,107],3,[502561763,71167402,707382685]),
  (740409671,[17,19,229],7,[708729442,537620538,234642089]),
  (741353159,[29,31,197],7,[618827013,499014363,50041932]),
  (747870971,[19,31,97],2,[429580984,272764727,571955010]),
  (754038979,[19,31,163],10,[339728914,277365160,723304179]),
  (760569811,[13,19,31,43],11,[515388600,9917041,111250186,128383604]),
  (764612707,[19,31,89],2,[595209788,717849842,141895733]),
  (771610027,[23,31,863],13,[519272090,363289183,363014096]),
  (772154111,[19,37,71],7,[327053541,621817550,187582354]),
  (772543003,[19,31,167],2,[591693931,752530636,637238651]),
  (781052999,[29,31,101],11,[429102139,178144175,14638550]),
  (786921671,[29,31,271],7,[540009141,390950217,385648320]),
  (799628831,[17,37,127],33,[338094865,352809315,62084095]),
  (803392591,[13,31,863],3,[64171401,735592622,173199195]),
  (814949939,[29,37,79],2,[187186169,435806571,793738088]),
  (821425291,[29,31,229],7,[559704858,660161763,621695360]),
  (829376791,[19,31,251],6,[376401971,228132663,658434627]),
  (831320491,[13,19,31,47],11,[823145064,752360591,305193337,728371326]),
  (833005031,[23,31,43],19,[398867812,501062005,443727792]),
  (844713871,[13,23,1223],6,[380293546,366767541,695444837]),
  (852329171,[19,23,149],6,[538700895,238188698,485904577]),
  (867365467,[23,29,61],3,[411452777,803274888,778381282]),
  (871415491,[29,37,107],2,[547038385,142594746,611886302]),
  (873404071,[17,23,967],22,[767249582,522957035,102139796]),
  (876205331,[17,19,271],2,[574867757,213601275,444274153]),
  (888457571,[17,23,227],6,[219815445,562931898,352435300]),
  (899656271,[29,31,229],13,[780163418,386882464,173935457]),
  (911056147,[17,8923],2,[335529682,421248791]),
  (912516991,[17,19,1223],3,[253704931,436594122,82981447])
]

private def pchunk36 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (920765119,[19,23,227],3,[243320161,654344105,594873098]),
  (930125659,[19,23,271],7,[530431966,476461863,178086415]),
  (930727799,[17,23,29,41],7,[913899980,423815857,538560482,759324543]),
  (937446511,[19,31,53],6,[139988668,229745955,758481737]),
  (940869931,[17,19,97],7,[850238969,496296600,766966966]),
  (941005591,[19,13873],3,[353182707,648036998]),
  (942571631,[17,29,191],7,[546262743,503186138,280056488]),
  (943109987,[23,29,457],2,[254486449,367029345,321071172]),
  (948699907,[23,37,127],5,[51558517,367650995,114697710]),
  (949621531,[17,29,449],2,[366822573,899622815,112042227]),
  (955256011,[31,37,71],22,[785922894,342647714,926894676]),
  (968341727,[29,37,127],5,[93898306,801319787,722546634]),
  (969144331,[17,23,29,37],12,[550076273,173683747,476336892,855430093]),
  (997582543,[29,31,43],3,[11988630,373607820,894599046]),
  (999423371,[19,23,1223],6,[113719757,799645213,456218799]),
  (1020170383,[23,31,163],3,[733765584,229708801,21111993]),
  (1022648771,[23,31,59],10,[822560101,437689758,583668477]),
  (1023939071,[19,23,179],19,[303738607,508686892,279458648]),
  (1029567631,[19,23,863],3,[318685253,836761042,612795583]),
  (1044224611,[19,23,557],2,[427880046,811911558,1015831035]),
  (1061590531,[23,29,53],3,[562942462,393887854,162197483]),
  (1071560491,[17,2099],7,[503492762,366755989]),
  (1071691391,[19,31,139],7,[794359667,971751777,237315648]),
  (1072515991,[19,23,29,31],7,[741411215,896825909,459976957,185109564]),
  (1078429171,[17,19,1223],2,[677331661,136725338,883401937]),
  (1091076559,[19,31,127],6,[728668915,668933169,16773452]),
  (1092583031,[19,23,191],21,[145240112,762727455,665594036]),
  (1097173507,[19,37,107],3,[895036923,943282543,954798353]),
  (1101792407,[19,11927],11,[486359490,493590486]),
  (1103375183,[23,13873],5,[499602948,702510136]),
  (1104078431,[23,29,107],7,[456927335,219937679,85252015]),
  (1106311823,[19,23,967],5,[343323265,704706015,340351704]),
  (1111769231,[19,29,83],19,[882507488,258553954,609601505]),
  (1120367491,[19,23,457],3,[138406448,486217083,96578941]),
  (1123094831,[34147],17,[1109200719]),
  (1126905011,[19,23,197],2,[1043744363,696368977,604401624]),
  (1137141391,[17,23,1259],12,[622405722,454663316,833118302]),
  (1139509471,[29,31,167],7,[583218171,860152884,477791658]),
  (1145352391,[17,23,29,37],28,[15890740,383555195,442984899,520509953]),
  (1153640671,[19,23,967],12,[66903264,206525418,575421254]),
  (1168688291,[19,37,127],2,[773942724,237155461,1010938785]),
  (1176837091,[23,11927],10,[195924673,515606477]),
  (1179205171,[17,19,23,37],2,[479909952,227062247,1145558561,801081625]),
  (1181180911,[17,31,821],15,[234804423,74630662,34881159]),
  (1184831831,[19,29,139],19,[998154415,326072466,227402076]),
  (1191936131,[23,37,107],2,[488677963,813277596,609218291]),
  (1192138091,[19,29,89],6,[317716006,27360713,560364123]),
  (1208036831,[17,31,229],7,[1137204723,154008378,84986843]),
  (1224342211,[17,23,31,37],10,[1123291930,767248231,598385500,773300293]),
  (1251712211,[23,29,83],10,[1103560242,913380379,463815387])
]

private def pchunk37 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (1253647627,[19,31,271],2,[889914051,792118939,864188150]),
  (1255824571,[19,31,71],3,[800623315,1232558486,178745048]),
  (1258809091,[19,23,29,43],10,[964207844,928195899,116250635,1119199243]),
  (1259830391,[31,37,71],23,[1223353594,293274706,50901967]),
  (1270353527,[29,31,139],7,[1185140450,88190555,75384523]),
  (1287371411,[19,23,31,43],19,[1059528957,266632235,70179124,1033678383]),
  (1293938647,[17,19,23,29],3,[489192181,491384172,393808616,703732841]),
  (1301163683,[31,37,271],2,[573752368,442516771,527115547]),
  (1312243703,[19,23,31,37],5,[782762455,666269426,42828372,935080611]),
  (1319903971,[17,19,29,61],2,[639162037,1011771824,1122740884,1259910437]),
  (1331085211,[17,23,29,43],11,[363073877,950948266,416401440,1308180306]),
  (1339701287,[19,23,1171],5,[1265967857,414903121,888148148]),
  (1340497159,[17,19,691],15,[268969712,1338376194,1299318700]),
  (1348256911,[17,19,139],3,[71647139,39803051,1077999745]),
  (1349030411,[29,31,97],6,[237081265,731588562,519565665]),
  (1368382471,[19,23,31,37],11,[100401342,135909862,789466643,930249199]),
  (1368949583,[19,29,73],5,[98188925,1002114862,1111351737]),
  (1387908391,[19,29,449],7,[349387438,824011554,1172272887]),
  (1389407111,[19,29,163],7,[429537481,249860965,750069075]),
  (1394914907,[19,29,967],2,[978382058,127849758,874877592]),
  (1397014711,[19,23,1171],3,[1263766535,736525164,1119634273]),
  (1423267847,[19,31,71],7,[49317214,441565923,1296737170]),
  (1425938411,[19,29,1171],2,[444076608,548828326,995307047]),
  (1432918631,[23,2293],7,[80896364,22173975]),
  (1434722719,[19,31,167],15,[1240745392,344341533,253904698]),
  (1436129707,[23,29,101],3,[1409224229,889900609,492572313]),
  (1441796539,[29,37,107],2,[699008390,81622553,369012154]),
  (1442667227,[19,23,97],6,[1251580072,764322412,848676115]),
  (1462190731,[23,29,73],7,[449760121,1236335520,15805966]),
  (1462919327,[29,31,229],5,[993600599,838617644,660857573]),
  (1467153211,[23,29,227],2,[146500228,1433658509,338826489]),
  (1477586111,[17,19,457],11,[1114701130,1022202289,527072749]),
  (1483974031,[17,23,31,53],7,[26421611,1433629074,626588597,241465643]),
  (1484388491,[19,23,29,53],6,[402563635,175687963,408209772,1263141472]),
  (1486823911,[17,19,29,37],12,[417589584,1012109835,660243774,399730674]),
  (1494703211,[19,29,271],2,[1132778805,27244712,1368479031]),
  (1501999591,[19,23,1259],7,[1433699286,1371050473,1188574609]),
  (1507973611,[17,23,29,31],7,[1028379267,3903018,405445099,508138583]),
  (1516315711,[19,23,31,41],3,[689041904,1407454256,1443006159,858007177]),
  (1518426911,[17,8923],7,[1515439145,851251006]),
  (1542639671,[23,31,89],22,[211124162,683805927,1088956365]),
  (1558639391,[23,31,167],7,[1324708656,634891804,182668361]),
  (1559886511,[17,19,29,61],6,[439918398,339266767,343097194,431202928]),
  (1570716967,[23,29,227],3,[657449235,1321430954,587574332]),
  (1579557211,[19,29,73],10,[261813481,691360199,1158608097]),
  (1608617011,[17,23,137],26,[883346777,743622429,1431344142]),
  (1611748139,[23,29,71],2,[657612764,133042342,770326684]),
  (1612220611,[37,1451],12,[45484531,1304981685]),
  (1641446291,[23,34147],6,[1403569789,342492645]),
  (1650887239,[17,19,23,37],3,[1485558440,438227559,1157362510,930347275])
]

private def pchunk38 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (1656386447,[23,29,457],5,[1100160050,698706876,242660669]),
  (1663820159,[19,31,83],11,[645965794,778403045,1632329238]),
  (1685209219,[19,23,491],10,[560816384,553154492,25336624]),
  (1686041267,[19,23,29,43],6,[87204245,1213792999,286870029,1636573204]),
  (1698739043,[19,37,71],2,[100338826,1449220855,544657009]),
  (1707970111,[23,31,61],11,[248997722,1535344334,1133184881]),
  (1712801399,[23,31,821],7,[1337908378,1657742532,603861725]),
  (1715703991,[19,31,97],6,[1328430547,1395896824,1322657158]),
  (1716021583,[29,2293],6,[1505226000,21656490]),
  (1729991231,[23,29,73],26,[1233025211,652850164,1475033912]),
  (1738215571,[19,23,31,47],2,[1365628347,647614755,1069972098,1146317640]),
  (1744004263,[17,19,29,31],6,[779568976,1588863476,983421735,167318902]),
  (1744518491,[29,31,59],7,[1192974996,196769235,1082820348]),
  (1766256311,[29,31,127],7,[255190105,1321041684,526344212]),
  (1782635471,[23,31,191],7,[1763309028,1260237673,1220993011]),
  (1786454671,[19,31,101],3,[235439829,677370737,1017988318]),
  (1793495887,[23,31,271],6,[912461404,1167093927,283946494]),
  (1815605611,[17,19,29,71],12,[566989168,1408117946,1351169082,1028599529]),
  (1818748231,[23,11927],6,[1070572236,919930571]),
  (1826611931,[23,37,79],2,[157227645,1791470554,432281638]),
  (1838634491,[23,31,197],6,[1731920693,1109921701,1353063564]),
  (1855854131,[23,29,1259],2,[1320576414,1516582925,416855262]),
  (1859255831,[23,29,863],11,[95014872,138595436,1296967632]),
  (1873542971,[23,29,31,41],2,[57120492,1405635512,1402301900,68469275]),
  (1931531603,[19,29,103],2,[508441280,71450947,1662708033]),
  (1933146671,[29,31,139],11,[497788040,1036019149,1368864093]),
  (1948017523,[23,29,137],3,[599148854,948641519,656990823]),
  (1952381443,[37,1451],5,[1798794819,1593084335]),
  (1967273491,[17,19,23,97],7,[76801416,1963145984,993187197,1185132241]),
  (1985572291,[23,29,449],2,[406244957,1824808601,949172024]),
  (1988520431,[23,29,71],7,[258071694,1962532166,1917074390]),
  (1999405871,[23,29,229],7,[918517743,676825217,1799047082]),
  (2007365543,[19,34147],5,[239160362,1300865184]),
  (2024648627,[19,31,101],2,[126933244,616938169,1475317295]),
  (2056127459,[23,34147],2,[2039559816,1162070867]),
  (2063091031,[23,29,103],14,[531442101,1280048834,14604413]),
  (2064479899,[37,1451],3,[1121525147,1476767963]),
  (2064763867,[29,31,89],11,[54213906,435240616,584724937]),
  (2074511011,[19,31,821],3,[1114361433,2057950055,920167996]),
  (2089412711,[19,31,271],7,[1511644541,1733265766,1841690855]),
  (2098863691,[19,29,97],15,[952383778,1120846096,244789158]),
  (2099335811,[29,31,71],2,[1737055387,365729721,10970090]),
  (2103421867,[19,11927],7,[2076982941,1471360216]),
  (2156564411,[17,19,23,29],2,[821859474,849463144,626470820,1973721816]),
  (2185414771,[19,29,101],7,[1218043631,1331787402,89168120]),
  (2227909399,[23,29,229],6,[738120717,2178840996,2214426975]),
  (2229053971,[19,23,29,41],3,[2133963567,1280795195,2103527886,1793644979]),
  (2232399643,[23,29,157],3,[1737459133,2070432733,178895093]),
  (2234161931,[17,19,691],10,[1604105422,878641249,251205980]),
  (2235657271,[23,29,1451],14,[109657690,1398210743,1534950685])
]

private def pchunk39 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (2246334091,[19,31,127],2,[491623283,162607719,865092135]),
  (2289795223,[23,31,197],5,[295461301,965912819,381581894]),
  (2290391291,[23,29,31,53],10,[1906853418,7679806,1877158863,512566462]),
  (2302689611,[29,31,61],2,[734024598,1094334548,329887689]),
  (2303747759,[23,11927],11,[1619908843,1947507190]),
  (2309995871,[19,29,271],14,[109392549,341002817,811129433]),
  (2317714279,[23,29,163],6,[2182039343,1732202874,1537786415]),
  (2349413431,[23,31,71],15,[513906341,1803328414,2176679219]),
  (2351112479,[19,31,821],7,[1077940287,2131077511,816167593]),
  (2381597219,[19,29,127],2,[1236556929,1528870177,2288991727]),
  (2421897011,[23,29,31,53],7,[916731745,2271719614,2187430248,1316404487]),
  (2440946531,[23,29,103],2,[301092556,2423758193,1956534648]),
  (2483884859,[19,29,31,47],2,[2421870333,1206259790,2117531293,2137942074]),
  (2520588071,[19,29,457],11,[1662401699,869664074,1555305996]),
  (2569304011,[23,29,83],19,[1955427277,862122516,282887082]),
  (2585328019,[29,31,229],2,[1486598827,319196790,145697698]),
  (2623343339,[23,2293],7,[43882397,816904893]),
  (2625815011,[19,23,31,71],2,[1935337544,2539541581,916914463,2498244040]),
  (2630534611,[19,23,29,37],3,[2145752938,468689585,1590625040,819492113]),
  (2636521603,[23,29,271],2,[455235519,2272275839,2560953225]),
  (2692737191,[23,31,139],14,[519093188,1874706199,1533090265]),
  (2727801539,[29,31,61],2,[510808471,854108988,532809251]),
  (2738255111,[23,29,31,41],14,[640678133,1704666432,586591076,1831825408]),
  (2744111371,[23,29,137],7,[2281835061,1152815780,1461180212]),
  (2800875463,[23,13873],3,[2256028122,1048062720]),
  (2800976543,[19,29,31,53],5,[1881210639,1520222288,126912108,2570283869]),
  (2808682031,[19,23,491],11,[681409831,390197406,1862295955]),
  (2816219407,[19,23,29,37],3,[1561908979,1991979501,378165058,646913032]),
  (2819082631,[19,23,139],37,[1948396834,2769736127,1821775898]),
  (2827950511,[23,31,101],6,[2273899228,1290314023,207268258]),
  (2838281447,[29,31,83],5,[2121494320,909320081,134576823]),
  (2881460011,[19,23,29,53],3,[838399548,555713963,1385568246,1421743501]),
  (2883090211,[19,31,163],2,[2332345543,7009180,504204905]),
  (2942357111,[23,29,337],14,[1770789505,388384951,346913989]),
  (2946348439,[29,31,127],3,[2297412897,968290884,810892077]),
  (2953696111,[23,29,457],6,[2568269388,2580204303,527305732]),
  (2961691279,[23,13873],6,[558100260,1104678975]),
  (2997824831,[23,29,449],7,[278873317,2950376880,1757533864]),
  (3002680591,[23,29,97],6,[2554035501,2353685663,1035181715]),
  (3015286891,[23,29,103],3,[2343989298,426990576,527774197]),
  (3048935891,[17,19,23,41],7,[2453467315,622480208,847662836,1152886490]),
  (3068260031,[29,31,71],13,[2365846034,2316428979,1407410793]),
  (3069614731,[23,31,83],12,[1991242565,2278949502,2651931881]),
  (3109992887,[23,29,137],5,[2991235054,1086619585,23683953]),
  (3129674263,[19,23,491],3,[2068063040,3077491994,2075095200]),
  (3184824371,[29,31,229],7,[493823223,2185131136,112624383]),
  (3186223811,[19,23,557],6,[251167019,1622816633,1050390542]),
  (3188413411,[23,29,103],3,[1737759774,1452346919,460304808]),
  (3200098903,[19,29,967],38,[2713055828,851475863,266635030]),
  (3247653683,[29,31,863],2,[2507644940,2897478513,705070793])
]

private def pchunk40 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (3291514591,[23,31,89],3,[643341726,2826687242,2285352572]),
  (3304399099,[19,23,1259],2,[398993127,323620604,1372362890]),
  (3377031811,[31,37,251],19,[874169307,939047372,2719793106]),
  (3378344971,[19,31,191],7,[2309568320,3097546672,2176825523]),
  (3412350943,[17,19,1759],6,[1465399443,3059255442,2213168150]),
  (3423357491,[23,29,227],7,[712817604,1655801071,878259355]),
  (3518605091,[17,23,29,31],2,[1793413900,967996929,3230129576,3334271]),
  (3550036799,[23,29,107],7,[3212465280,802094400,2166068600]),
  (3555937771,[23,31,127],2,[1400400717,471704147,659411093]),
  (3571056347,[19,29,31,43],5,[52170833,2397323263,2638405433,357199168]),
  (3575808391,[23,37,107],6,[2535961869,1569741962,3549781995]),
  (3590861891,[23,11927],2,[3203297025,541745157]),
  (3602540371,[23,29,1259],3,[3131849532,1947602377,770024250]),
  (3646554367,[19,23,29,31],5,[2395096381,1101910214,2952797521,1665071621]),
  (3786112331,[17,19,1171],7,[346177522,3776509267,2306712400]),
  (3792782111,[29,31,83],23,[2707111713,271393662,1143997919]),
  (3802236491,[23,31,127],2,[1168423093,1391551621,2394961755]),
  (3837004211,[23,29,137],2,[655732144,737093933,2973796781]),
  (3844679983,[19,13873],3,[3129483734,2570824826]),
  (3853377727,[23,29,271],3,[1772764641,1053049079,516277053]),
  (3902452919,[23,29,31,61],7,[508941291,3006665025,1700502876,337823764]),
  (3940415891,[23,29,31,59],2,[49487742,1883738563,3485945901,1903510093]),
  (3956963011,[17,23,337],10,[2192371685,2215029960,2548957649]),
  (4066959131,[29,31,89],6,[1901032495,441742601,1851227487]),
  (4080883423,[19,23,29,41],5,[2129044745,1703130187,493820404,1012779991]),
  (4132814071,[19,29,191],6,[771239210,3291173132,670386782]),
  (4199625431,[17,23,29,37],11,[3614063084,3983728252,950756518,3178423940]),
  (4240899391,[23,29,137],12,[3454262672,1943505628,821860688]),
  (4244183791,[23,37,127],6,[2323889847,3910755695,3890616243]),
  (4294376087,[19,29,229],7,[2714779258,3147459535,1961093593]),
  (4295006431,[19,23,29,79],6,[1747042222,3247859103,3372878501,4185299828]),
  (4302810331,[23,29,139],10,[116052008,3114238498,2321834477]),
  (4328001679,[17,19,23,97],3,[636032887,454713820,3313442341,2853646044]),
  (4352339083,[19,23,29,37],2,[1466578777,3537103728,2465642568,363203064]),
  (4374744947,[19,23,29,71],5,[4012010674,362457352,1693745649,1227680459]),
  (4453766591,[31,37,251],7,[1325327086,140517635,3927226106]),
  (4538153231,[23,37,127],19,[1329841083,3684793047,1782936451]),
  (4555280731,[17,8923],11,[3757551439,863663713]),
  (4569503611,[19,23,29,101],10,[525408163,2213537671,3008243257,1712637908]),
  (4612365031,[23,29,149],6,[3676077770,785560527,1232217223]),
  (4635918871,[19,23,31,61],6,[1558881001,1620772951,414008127,2467480029]),
  (4652500399,[19,23,31,37],3,[2220013443,4310091996,2448367458,4299376459]),
  (4703526647,[29,31,89],5,[3040424238,3806045833,1251367034]),
  (4719178411,[29,13873],12,[3887675233,1720989269]),
  (4743010091,[23,11927],2,[4019953107,3981786415]),
  (4800433639,[19,23,31,59],3,[277593449,4487985652,1998637237,3749139754]),
  (4916378479,[23,37,271],3,[3377928459,1311487129,3889304847]),
  (4960774183,[19,23,1223],3,[3936507584,4533302768,1651685118]),
  (5017402391,[19,23,31,37],7,[654682751,2705270656,2767773701,2866853361]),
  (5095228139,[29,31,149],6,[2162569499,905523253,4987646203])
]

private def pchunk41 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (5153053907,[23,29,227],2,[5102633996,1476963336,1517966188]),
  (5178407911,[23,29,1171],6,[1031495148,4823421646,4193674617]),
  (5233555471,[23,29,31,59],7,[2981917736,4368524999,2868424957,4151141299]),
  (5270320511,[23,29,457],14,[2875496231,4523039204,1584901425]),
  (5347906411,[23,31,191],2,[725476866,1312892979,4833601356]),
  (5365970611,[17,23,457],2,[3941882271,885565231,2841099408]),
  (5416617623,[23,29,967],5,[5156630261,1996672809,2902060202]),
  (5620628911,[23,29,31,41],7,[4060475302,762777546,487814777,2869226988]),
  (5621450011,[19,23,2293],12,[2793527400,5269126152,5595446339]),
  (5647509011,[29,31,191],6,[1626338423,764369719,4531911558]),
  (5652468823,[17,23,29,83],5,[2101594696,3536624576,1581305861,5493505366]),
  (5687251571,[17,19,1759],10,[4682273764,48521154,981789163]),
  (5745811471,[23,29,127],3,[2443643285,1686521944,2701011805]),
  (5780965499,[23,31,163],6,[551544564,3023568083,2430025635]),
  (5835843131,[29,37,107],2,[3344419204,4915074288,5409910854]),
  (5917272791,[19,23,557],11,[1499867581,2960651527,2204597879]),
  (6022096627,[19,34147],5,[4042087257,2196836093]),
  (6025684211,[31,37,251],2,[5344339158,4494298486,5844408850]),
  (6153088631,[29,31,163],7,[3079356805,4931083981,2942941478]),
  (6176212771,[23,31,167],2,[211838319,5266233977,995213476]),
  (6201981787,[17,19,23,139],19,[1721817690,4931178337,600127441,2390942389]),
  (6205539887,[29,31,97],5,[4178211907,3575758187,4017542645]),
  (6212122771,[29,37,1451],7,[5203729748,32918560,6136776704]),
  (6234431659,[19,23,29,53],3,[3944363659,4692184124,4707722307,4950131885]),
  (6249943411,[23,29,967],3,[5141323058,1847478151,5382500380]),
  (6298007431,[23,29,31,71],11,[3587980450,3269492809,4224892989,1586970843]),
  (6645341011,[23,29,227],3,[3057967750,6289945526,4442275297]),
  (6664392463,[19,23,31,53],5,[885562586,1499919800,6600949705,3057962357]),
  (6691115887,[23,29,967],3,[5787643208,3842435908,4702506862]),
  (6702485791,[17,19,691],3,[101643911,3722148542,976515224]),
  (6723406691,[19,23,29,53],10,[6402701247,5430833529,3454472427,4459472456]),
  (6741148891,[23,29,149],7,[5809538871,3427065195,1192175047]),
  (6749279447,[29,37,107],10,[6547934440,4704849516,2731483420]),
  (6750113371,[23,29,337],3,[2564296989,4384009275,3088937855]),
  (6856001231,[23,31,229],7,[49535781,910694344,2415479121]),
  (6915878971,[17,19,23,31],7,[4038544564,3167179149,6636911875,1186756920]),
  (6995963591,[19,23,1223],11,[1542719820,1379223377,532464721]),
  (7026891691,[23,29,227],2,[3275434048,5905907130,255263111]),
  (7066895683,[19,23,29,71],2,[6722198343,3793772024,6733365861,5195564973]),
  (7165939111,[19,23,37,79],6,[365477389,633957858,2157620876,4276881801]),
  (7265691031,[23,29,31,53],3,[4663521617,6763669995,4713407678,7231168965]),
  (7352174831,[19,29,31,43],7,[6116897053,3016555063,5561503415,4767451040]),
  (7371870991,[19,23,31,97],15,[599195425,2866534936,3019480131,2847061496]),
  (7413324811,[23,29,31,37],3,[1083940197,7121518091,2929821316,2931859254]),
  (7448302291,[23,29,137],10,[513877348,7373311365,1800180637]),
  (7555515871,[23,29,167],3,[2219392522,3293772169,4745971185]),
  (7587867211,[23,31,271],3,[1023991811,4365268199,6294615529]),
  (7588238659,[19,29,2293],2,[2771875013,2036154077,2284789416]),
  (7610341891,[23,34147],2,[5988151170,525198539]),
  (7631260391,[29,31,167],23,[656223188,2944758918,2647308777])
]

private def pchunk42 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (7671770107,[19,23,37,79],3,[705988275,270290561,6549127717,6717663594]),
  (7675865671,[19,23,31,101],12,[4087764926,7055402346,1201655390,4156733233]),
  (7712546843,[19,11927],5,[4667265081,4490171246]),
  (7754167331,[19,23,31,37],2,[1644101427,7326622917,5842120415,6542588578]),
  (7986397871,[23,29,337],11,[917593247,5448219890,955933567]),
  (8035388791,[23,31,37,71],6,[3568225336,389069468,2322179756,6188982648]),
  (8054525711,[23,31,863],7,[5285789981,6358866170,2265691348]),
  (8214765331,[23,29,31,41],2,[3981066467,2037044207,6118568175,7695758166]),
  (8217691483,[19,23,31,101],2,[6063259984,5443280828,1003664146,5466028629]),
  (8237859631,[23,11927],6,[6515231345,4469218414]),
  (8261300587,[19,23,29,83],3,[2534016304,3560056704,79866434,1929813277]),
  (8402929627,[19,29,31,53],12,[756858315,3496774325,7850428046,2213441834]),
  (8420494811,[29,13873],6,[3902323615,2228485184]),
  (8514844339,[19,29,31,83],3,[2281907436,1749619649,8260825252,6055057288]),
  (8587047379,[19,23,29,73],3,[3722401966,396987680,6340691899,7542061586]),
  (8614515911,[17,23,31,71],7,[1106056981,2713042321,8057031044,1699160507]),
  (8615485591,[23,29,31,43],11,[3917893601,7138918091,6579702029,1242894027]),
  (8668914959,[23,29,31,59],19,[6639246037,2011390739,1358698655,3157377890]),
  (8720021311,[17,19,29,31],3,[8169921671,5595758357,2370163494,8508447386]),
  (8966767811,[17,23,29,79],7,[1594168217,5171236637,4064469315,7377998403]),
  (9146807671,[17,19,23,41],3,[5736825965,5737097381,6692353786,2759430832]),
  (9416926111,[23,29,31,47],12,[3856861990,2267039580,899736501,4539367332]),
  (9478879411,[19,37,449],7,[8620539663,7939847867,3401482750]),
  (9697316903,[29,37,127],7,[716576826,1044295216,1017611244]),
  (9888460891,[19,29,457],7,[8467161751,4066957250,5794151433]),
  (9951219791,[29,31,149],7,[34869151,709477429,2446803514]),
  (10022477011,[23,31,271],22,[664929925,7005337764,2662257146]),
  (10081650307,[23,29,31,47],2,[7873470015,5754254767,720284065,1980906845]),
  (10119263771,[19,23,29,61],2,[6000575568,4932780840,4068716628,4041089391]),
  (10224036131,[23,29,1171],6,[8572727562,1610691544,419391243]),
  (10429829411,[19,29,31,61],2,[1428091988,5860528298,37991964,4718306736]),
  (10436690083,[19,23,31,83],3,[3394004745,11211515,4044635994,9549518264]),
  (10517109331,[19,11927],2,[4528840917,4349053325]),
  (10555815271,[17,23,29,31],3,[1770847031,2976495788,10126025587,6067013468]),
  (10563815131,[19,23,31,139],2,[2697864855,4386911131,1036183964,3577761361]),
  (10742729999,[19,37,449],14,[1715741979,9161453869,5843890412]),
  (10798477691,[17,23,31,89],2,[10790275914,9421385348,1700858506,2426543556]),
  (10839083179,[23,37,1451],2,[6390366318,2361505190,5180005521]),
  (10898805347,[23,29,31,97],2,[5334054923,920592476,2072090506,3921303457]),
  (10997139011,[19,29,821],10,[8608845166,1143169266,1834938568]),
  (11290248971,[19,23,29,89],7,[2774605686,565193215,7318427807,9016479463]),
  (11323801831,[19,23,31,149],3,[8254613927,8490576142,6009255967,5459876537]),
  (11461422883,[23,37,1451],3,[9001597085,9111622002,4490348175]),
  (11673886027,[23,29,821],2,[5905917285,6770932785,9960872417]),
  (11686362871,[19,29,457],3,[1931947004,3721709668,3775762]),
  (11797675891,[19,23,29,31],11,[5967555925,7824402470,1033411732,7798354970]),
  (11817045571,[29,37,1451],3,[5749267061,4842279926,10373806512]),
  (11821247671,[23,29,31,59],6,[11790993857,5556155897,10739987930,2812288927]),
  (11823922111,[17,19,23,53],3,[6667815135,6928579971,5912680909,1411017339]),
  (12039948691,[23,11927],11,[11756999337,3499179856])
]

private def pchunk43 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (12260747311,[23,29,271],3,[11022625489,8617540031,10538124180]),
  (12647064431,[19,29,2293],11,[3210209784,7297362284,10963154775]),
  (12756261611,[29,31,191],2,[769648789,11743897360,5895084611]),
  (12926119831,[23,29,37,79],11,[4232739547,7494730763,10989925077,10060235774]),
  (13105276031,[19,23,29,79],14,[1540687065,12755955426,8147475293,2310246326]),
  (13297585471,[23,29,31,97],7,[930081060,10927074526,3709039860,7673256471]),
  (13311207911,[17,19,23,179],11,[8070246312,12371142950,9794571638,3059702707]),
  (13392651647,[29,37,1451],5,[2551433342,10986495904,6663909765]),
  (13608665071,[17,19,23,61],6,[4774903081,7981016648,3670320537,9329994849]),
  (13845939511,[23,29,31,101],3,[30879473,9605889506,7334721296,1784293598]),
  (13986860603,[23,29,227],5,[6555203287,7227249516,7978305049]),
  (14029354483,[19,23,31,71],2,[6040268299,13570135584,9212164301,6825375683]),
  (14110579939,[19,29,31,89],11,[1739699644,2374352996,12041884255,7410197867]),
  (14362066447,[19,31,37,71],3,[4057090650,4335260241,6914669966,216164449]),
  (14488555831,[23,37,251],3,[6068060744,10403660969,3954056504]),
  (14896883387,[23,29,449],2,[2359838551,9409676023,4263215442]),
  (14941934591,[31,37,271],22,[8470590388,12351139047,11558364591]),
  (15192947771,[17,19,37,127],2,[5724913264,2377286318,10102411064,7059188165]),
  (15229727059,[23,29,31,71],2,[2233104314,8474488726,9553250111,9463041302]),
  (15264459211,[19,31,863],7,[8603835072,2106527630,12768968031]),
  (15372729191,[23,29,31,43],7,[13717207675,1971419237,4567724275,3362789252]),
  (15488503031,[19,31,37,71],11,[6871133005,6642376128,3598518735,6924673866]),
  (15495169691,[17,23,37,107],10,[10382189900,2030570483,7374490382,1409280129]),
  (15651726091,[17,23,31,43],15,[13292553353,9450537114,572112618,1589052254]),
  (16115417683,[19,23,29,137],2,[9877535624,9416128033,5957123299,1789486608]),
  (16272258731,[19,23,29,83],2,[2314401073,5844810520,3995786403,27492848]),
  (16629890791,[23,29,31,83],6,[27007873,12442459003,8106067665,9788634169]),
  (16721923219,[29,31,163],7,[28176945,14086651640,1810989825]),
  (16843608263,[23,29,31,97],10,[13730283937,6315152649,5569115742,6258636329]),
  (16864065791,[19,29,1259],22,[3366662643,9999672959,14226147297]),
  (16893290831,[29,13873],14,[2516736960,5431293760]),
  (17031422123,[29,37,127],2,[9789630897,12156767866,13175747480]),
  (17059168127,[19,23,31,37],5,[109053408,2379670062,15929055836,10549030727]),
  (17061754711,[17,19,1759],6,[15787660112,10054573226,14046343926]),
  (17107700611,[17,23,31,47],10,[5648450576,13426099552,911827257,2232679779]),
  (17132277163,[29,31,167],5,[14348112973,3512744128,11570994810]),
  (17158751611,[17,19,29,61],2,[1756384267,10322560582,15809472810,5756493978]),
  (17379372011,[19,23,29,137],10,[14918188681,10559250887,2973387018,3565249609]),
  (17478312307,[19,23,31,139],2,[9337712633,14700864252,11755444904,10800041553]),
  (17683828163,[19,23,29,41],2,[15146358237,13286226754,5153328421,1314272008]),
  (17832051571,[23,29,31,89],10,[2078651256,7645007288,15905025903,17350975532]),
  (17847766091,[23,29,31,59],2,[8003557242,15671668426,4085595637,14015585408]),
  (18149864191,[23,31,37,71],15,[8168333424,12664072859,985575049,18017179478]),
  (18272863883,[31,37,271],5,[12613474900,7044538645,15016076605]),
  (18516708211,[17,19,23,83],10,[4711639666,15677482434,2648090734,4944060181]),
  (19594400827,[29,31,191],5,[17097100794,17258549564,15729968636]),
  (20020251791,[23,29,2293],11,[4429156735,3087462630,12260224272]),
  (20021249623,[29,31,863],6,[16301755121,9253239412,15575836366]),
  (20262312071,[17,23,31,167],7,[6600359587,10842905030,624898060,11829572672]),
  (21067975391,[19,23,29,127],7,[9961294779,3602835342,134064481,1231724918])
]

private def pchunk44 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (21509385899,[19,29,31,37],6,[1482852127,14747415985,18132084620,15148292688]),
  (21892683539,[23,29,31,149],6,[10951809104,1419962197,20988616012,5964846841]),
  (22359904711,[23,11927],3,[6053632770,7348266406]),
  (22893781171,[23,29,31,167],2,[18727542751,8058122861,1854218451,14228195224]),
  (22916459171,[23,29,967],6,[8900888555,15719334652,8693870815]),
  (22978565611,[17,19,23,103],2,[818475081,13069501270,19174163862,11045015482]),
  (23092080731,[31,37,271],2,[3045582928,15629855476,15707650828]),
  (23174261111,[17,23,31,191],11,[7259634265,3095498243,8603748309,5945405790]),
  (23444150731,[17,19,2417],7,[10593782838,8574451453,12782649770]),
  (23455141711,[23,29,1171],6,[2273624750,9743429022,40273367]),
  (24038873431,[29,31,271],15,[15874671265,3162638997,18462851609]),
  (24163577131,[23,31,863],2,[7338284702,421728890,14708571684]),
  (24499107491,[19,29,31,59],10,[14438493178,12481430330,14320343062,4682244185]),
  (24803870911,[19,23,1223],6,[892144747,10297160964,273815275]),
  (24818522191,[19,29,31,37],13,[22638519083,22000788653,22140559510,11608738331]),
  (24852545719,[19,23,557],6,[19771908473,21556024770,8742378921]),
  (24997394423,[19,29,31,43],7,[897250150,7478620189,24990747407,12579272014]),
  (25324227787,[19,23,29,137],2,[18553599442,16371076552,9605493263,403140592]),
  (25337828671,[19,29,1171],39,[17821872903,13448106670,24735063076]),
  (25458142711,[23,29,31,41],3,[7097306655,14088319803,17140737620,5689980415]),
  (25517278931,[29,31,863],7,[18679077214,6175611704,2416535449]),
  (26254207211,[23,29,31,97],7,[747099324,22804236562,20703345495,20688516426]),
  (26714570611,[23,29,863],3,[15305676590,17639155167,19358977898]),
  (26859029471,[19,23,29,137],7,[12614668100,17018806113,14291714975,20368682616]),
  (26922901391,[23,29,31,89],7,[26335432074,2446872122,14333533064,24863893620]),
  (27162365231,[17,19,31,271],14,[2806130084,16653393780,9514368886,6615232172]),
  (28063775543,[29,31,191],5,[8654791098,5401074633,9584066149]),
  (28075049003,[29,31,821],2,[18761756808,7233368864,19811712003]),
  (28308567211,[23,29,967],7,[1224588556,21420944346,3332162022]),
  (28321742723,[29,37,449],5,[18323413992,6938794844,10206074060]),
  (29183724571,[23,29,31,47],2,[2196660051,23430133641,6021507945,15627924221]),
  (29933939491,[23,29,967],7,[2221384603,14938170182,25104143769]),
  (30110483131,[19,34147],3,[15447432380,18797439377]),
  (30282255823,[19,29,31,191],3,[12409054643,9364335944,30271441541,24385005340]),
  (30454133711,[23,31,251],14,[6025454199,10430748343,9344292795]),
  (30670286791,[31,37,271],3,[17300161994,27270944109,16770302774]),
  (31122629539,[23,29,457],7,[17003343183,12633492801,3142533791]),
  (31393268791,[29,31,229],6,[16583274082,2507571628,15358954065]),
  (31916596531,[23,31,863],2,[24774727074,28022010657,7561331512]),
  (32501897611,[19,29,31,41],7,[10446436309,29595449928,9207703817,20285985020]),
  (32658701191,[23,29,31,163],3,[20140021288,2740193998,7693343745,8596619773]),
  (32909306431,[23,29,31,53],3,[9975650887,24653802650,27943800972,8075150904]),
  (32978148191,[23,34147],19,[9660607237,10694166911]),
  (34010630611,[23,13873],3,[12517704541,14934993772]),
  (34196949931,[19,23,29,37],2,[6140688353,33249457449,20054457474,24060296193]),
  (34470372091,[23,34147],2,[11833570164,28123960650]),
  (34701081871,[19,23,29,59],24,[771260142,26465807578,26491002721,22749366657]),
  (34716483803,[19,37,1451],2,[13120239816,29067074603,10070464017]),
  (35025580591,[17,19,23,157],12,[24587994128,11601976900,8490164336,29104464313]),
  (35470853419,[31,37,271],2,[18536255953,31172033029,31162675577])
]

private def pchunk45 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (35597316431,[23,29,31,41],19,[18906872777,12859285946,31739843604,32892557734]),
  (35791213331,[29,37,449],6,[33536708327,30643301595,1839559229]),
  (35877389731,[19,23,29,61],15,[5023779078,28934423383,5246170930,6582340069]),
  (36248855371,[23,29,1171],3,[29421951045,9384039145,4487251979]),
  (36306997819,[29,31,229],3,[28730969411,1491223015,7124742237]),
  (36411381007,[23,13873],6,[11176415060,17325362968]),
  (36634888291,[23,29,31,59],2,[15655361243,30143928097,4163902218,2451753603]),
  (36763356631,[17,23,31,101],3,[18572848064,30907217119,19018725839,18641382345]),
  (36856759171,[23,29,1259],3,[32203693838,18048208514,26470677558]),
  (37144182811,[23,29,821],2,[30412037623,16056762741,5015385385]),
  (37258272871,[19,29,31,47],6,[36168382615,23452300134,36576534417,17575159576]),
  (37876748911,[23,29,31,61],3,[35407064591,27952355212,18800594387,13645907084]),
  (38972936731,[23,29,1259],7,[24848699186,29372496630,20663215886]),
  (39126240011,[19,23,29,127],2,[28760475231,8010939836,24594106282,32806875275]),
  (39154605491,[29,31,229],2,[38366706112,39114685423,32460006958]),
  (39344402371,[23,29,31,41],2,[15508637877,10136483962,26308883951,35158241578]),
  (39933623731,[17,19,23,179],2,[10340396444,10563118873,3727125302,13480940063]),
  (40935825547,[23,11927],2,[17588932064,40626193765]),
  (41027109971,[23,29,37,127],2,[11425744355,16287161808,26445843728,25521699200]),
  (41263641511,[23,29,31,43],6,[40712138620,24700967162,361416056,4010506808]),
  (41420909531,[19,23,557],7,[12876648972,26105965132,39718735225]),
  (41608120331,[23,29,31,89],2,[3654541626,13841950754,24589702547,6147505158]),
  (42099887831,[19,29,449],7,[14554171782,11262349378,26640398883]),
  (42756851743,[23,29,31,97],6,[21798503017,2601952091,6690186536,28022242911]),
  (42935236891,[19,23,29,73],7,[42820870337,13684010701,34211201982,31608320177]),
  (42965923183,[29,31,271],6,[41599101170,23529871647,36882748847]),
  (43602845287,[23,37,449],5,[28464127270,24757836537,11516892244]),
  (44117894591,[23,29,31,163],7,[27648921211,20834340759,12803305083,24376238486]),
  (44442688907,[29,31,821],2,[18045192704,12300307750,18603824085]),
  (44520020887,[23,29,31,101],5,[31081020551,17566704704,4396400659,34635768951]),
  (44854599791,[19,13873],11,[8246300028,14712042974]),
  (44916386971,[23,29,1451],12,[37713179994,21687972002,31541310559]),
  (45403176911,[23,29,31,127],7,[11609650397,12638044005,20619688729,1770893104]),
  (45910002139,[29,13873],2,[1356131725,1470495272]),
  (45915216803,[23,29,1171],15,[15609224677,12402799864,23690968404]),
  (46716249119,[29,31,863],7,[16062095064,459186106,18446973359]),
  (46771023391,[19,29,31,59],11,[39339748167,43850143657,35855697301,9031017369]),
  (47536936591,[29,37,449],3,[18519596880,17774695326,32237132335]),
  (48378702919,[23,11927],3,[15960704179,19577808058]),
  (49964192279,[23,29,31,71],7,[2408044049,18072155430,17697218675,576969963]),
  (50595114571,[17,23,31,139],2,[32862363519,27273090916,33199178751,40125395430]),
  (50802577607,[31,37,271],5,[45899599026,707329219,42454021185]),
  (51177504379,[19,23,31,37],10,[25310916799,19245524927,21005261906,49197634367]),
  (51537215731,[23,29,31,83],2,[47866097238,42323316328,17096773733,19747627623]),
  (52573053391,[23,29,967],3,[46870585124,42540461580,958840714]),
  (53278633591,[19,23,37,71],3,[41235667829,14656778511,31498410330,15449067359]),
  (54190888571,[23,29,37,127],6,[1565167077,46366635213,51926726398,37088141896]),
  (54340683431,[23,29,2293],22,[8228642235,37915079994,5633978790]),
  (54568516003,[19,23,1223],5,[9193099443,53342036770,43171913141]),
  (54755130431,[31,37,251],11,[2039498686,42379429187,15972163733])
]

private def pchunk46 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (54818591647,[31,37,271],6,[10193319624,21826147622,28485422296]),
  (55414328971,[17,19,29,197],10,[25639181905,8504459993,40896142941,2704790244]),
  (55639361779,[19,23,29,43],7,[26777556902,10841545093,54378268313,49918140326]),
  (56247721531,[23,31,37,71],7,[44693165899,44270237953,11366114757,4159941]),
  (56272134283,[23,13873],2,[27551248525,35367644387]),
  (56283773911,[19,29,31,71],3,[47854833197,16089124678,38946508598,23894709853]),
  (57636930731,[29,31,863],2,[8805665819,30790667923,23885866999]),
  (57778361411,[23,29,31,191],6,[6355068973,2750161459,48438310560,9875112364]),
  (58130366659,[29,31,271],2,[35163957469,42885946586,49076975650]),
  (59593388471,[23,29,31,197],7,[42336617590,46950343380,44400404611,12193098075]),
  (59698607431,[19,29,31,89],11,[7517029105,55061886672,39782063548,57890202615]),
  (60230240071,[23,29,31,97],7,[41399331596,52194706323,6747376965,33631933730]),
  (61981581971,[23,29,31,229],2,[32130168615,50382733107,54063615850,61419546444]),
  (63853059271,[17,19,29,227],6,[17782413128,54893616354,1236484884,45709097639]),
  (64016405311,[23,34147],11,[27713916543,15221768386]),
  (64265619419,[19,23,29,149],2,[50086686179,30753386683,45996092681,61860593742]),
  (64415641291,[17,19,29,229],3,[38593479564,16173500792,19616488754,14900195592]),
  (65854666879,[23,29,967],3,[12236722516,57944324305,47142422914]),
  (69270744731,[23,29,37,79],2,[16926753046,29524128263,30513178212,62099113864]),
  (69522783331,[17,23,31,191],11,[7134153020,45155847427,25794358031,2909658636]),
  (70216512367,[23,31,863],6,[61346445147,19236225018,69901500766]),
  (70951821487,[29,13873],3,[6159091043,44668450463]),
  (72826254931,[29,31,821],3,[44880939710,52334914506,8885821492]),
  (73349383031,[23,29,31,271],7,[19596931358,23139579333,33076495408,38791344047]),
  (73612311763,[23,29,31,167],2,[30773202358,4726596313,7947834946,61010240944]),
  (74695549111,[19,23,29,127],6,[65961131750,40996617051,3401313956,13809358571]),
  (74841288611,[29,37,1451],2,[12482769621,20675382315,45646664376]),
  (76516670231,[29,13873],7,[46340530401,50272780792]),
  (78858149371,[23,29,31,127],7,[38799313637,9626924380,46596000378,62333338624]),
  (79310670011,[19,29,31,191],6,[22434127024,33574744464,67751338058,27333392538]),
  (80065650211,[19,29,31,101],19,[51074471050,12147764830,47918829648,47588065168]),
  (85187900491,[19,29,31,127],19,[18914726408,4325971931,53343899548,79883193900]),
  (86677149791,[23,31,37,251],11,[75324202467,67399632328,74804405564,27044080174]),
  (90780011323,[23,29,31,43],12,[67341162323,12977815277,8450776998,89701256981]),
  (90947526671,[19,23,1223],7,[52714946856,8537054159,7448427043]),
  (92340167011,[19,23,29,157],10,[70236437256,57669959469,44782654805,86862330174]),
  (92732269631,[19,23,29,43],7,[18675271622,9467234726,12844449392,22775147340]),
  (94457521159,[19,23,29,73],3,[51001335555,52378720295,21076091559,40337190551]),
  (96883944431,[23,29,31,271],14,[4980492923,93567674986,68122083937,48629943451]),
  (99612923411,[23,31,821],6,[63146762412,43036503209,28303060883]),
  (101675881231,[19,29,37,127],7,[31736480594,4953514429,1170017986,54979478431]),
  (101953441591,[17,19,23,457],11,[4935244359,87424299431,69612182563,66440206916]),
  (102808318471,[23,29,31,61],6,[59986092475,98116000401,76237726463,84827681304]),
  (103823172311,[19,23,29,337],11,[28425549861,72292321093,582040356,68241427837]),
  (107373639991,[29,37,449],3,[4981740847,42375402365,30671686782]),
  (108516428203,[23,31,863],12,[40620738409,80367621238,21068255435]),
  (110109176087,[23,31,37,71],14,[79500949514,57484681053,65129496680,36833057145]),
  (116554011883,[23,29,1171],2,[115010102555,64332200676,86737610593]),
  (117199265107,[23,34147],2,[10253554749,6275520378]),
  (119662141171,[23,29,31,71],12,[74775324929,70312757158,104364796743,105156345384])
]

private def pchunk47 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (122323271071,[23,29,31,197],6,[109807969979,17708950045,107031317130,118178610106]),
  (122552705731,[23,29,37,107],3,[52281382680,18139982135,116687417752,56242739819]),
  (124262728591,[17,19,23,557],19,[25528460075,1872526051,116079209790,32108879418]),
  (125512048663,[19,23,29,97],3,[93655958740,26592784335,89259551044,41540671265]),
  (126706126691,[19,23,11927],2,[11147277113,30327704680,88207799516]),
  (128117236171,[19,29,31,191],7,[78751321853,50371027114,123335109718,71126634396]),
  (130166136283,[29,31,821],5,[47795115051,43846342721,77734145864]),
  (130687803247,[19,23,29,101],3,[125878006424,121766645851,56033143919,48120347842]),
  (131617438591,[23,37,1451],11,[91457832644,29914793291,61212474539]),
  (132141861391,[19,29,31,197],6,[119838509469,27497603794,78769462863,113518132652]),
  (137745650407,[23,29,1171],5,[134971276533,61242523998,35210463393]),
  (142983315931,[23,29,31,149],2,[118386806226,64956625761,29137416632,112777110641]),
  (149371612391,[23,34147],19,[54808026592,114384500083]),
  (151554759511,[23,29,31,167],6,[78423386745,4377570656,19257945393,67831619740]),
  (152407732819,[23,31,37,271],2,[98267620398,89430725907,107586354048,78057375960]),
  (152672387011,[23,31,37,71],10,[134018673018,5668006690,138545585075,23514174825]),
  (158915237911,[23,29,37,79],11,[54475568335,20625902446,22835321168,90818492220]),
  (161644565111,[23,31,37,271],14,[130177141589,104699029063,44583016463,95222291827]),
  (168957018959,[23,29,31,139],19,[10687973101,3058657477,19469650331,4340783138]),
  (171493752431,[19,29,31,59],7,[125386607884,90539576750,47552097765,146495113541]),
  (173335084231,[23,29,31,191],6,[70704609448,51696863851,38448508719,52599576288]),
  (181534989091,[19,29,31,229],2,[16400848354,86495646661,15097511056,137072738651]),
  (182047214119,[23,29,31,59],3,[170287851977,118133796490,33036537973,109512098304]),
  (186167443463,[19,31,37,251],5,[159485058003,129499575871,126445645546,185305256107]),
  (187893511807,[23,29,31,89],19,[123899999690,181609758216,174209416456,118969421708]),
  (191242253203,[23,31,37,71],3,[56514335977,33970817682,19816894125,7065641226]),
  (194256686471,[23,29,1171],7,[13294667285,66982453766,100522856229]),
  (197261657539,[23,29,13873],2,[26365365501,83769779420,56406296714]),
  (198207874411,[19,23,29,337],3,[28143650155,167847055322,140999672104,77522020683]),
  (200560490131,[17,19,23,29,31],34,[34401738998,166958054870,35027894206,119149841069,81767956724]),
  (207820598371,[23,29,31,229],12,[195984442443,61046392180,196554413385,196899213250]),
  (210126086171,[23,37,1451],2,[3747769193,208148250425,166943880347]),
  (215730805291,[17,19,23,967],3,[4681487531,146819993825,22473885925,189220278098]),
  (216087753883,[19,23,29,167],2,[110853153513,4357264204,157470320610,53832054537]),
  (217767034759,[23,37,1451],3,[159281075604,29938395420,83163079265]),
  (219073766143,[23,29,31,71],3,[145274245789,33334917772,169960516468,78224041275]),
  (222439816327,[23,29,31,61],3,[166973572571,138033813939,110270336225,126579490761]),
  (230939919211,[17,19,29,821],11,[74086599729,57400052295,97168251149,23947546804]),
  (237415188271,[29,37,1451],3,[102625762954,41940713035,3689321317]),
  (239378649511,[17,19,23,29,37],6,[164509397940,111594169303,31645045725,198745252248,32005461711]),
  (245936166631,[23,29,31,271],3,[242147957612,109367579725,7254324749,40892310701]),
  (246828599291,[23,29,1259],2,[208847703739,217161365964,87974011319]),
  (255471331831,[23,29,37,127],3,[109981441340,62969255914,29890681501,23960706957]),
  (260056903471,[23,29,31,271],6,[251333901446,208411606885,150349863093,235255885212]),
  (260156678783,[19,29,13873],7,[191065337424,102290010377,199608988062]),
  (268214996479,[23,29,1451],3,[205467965922,157424324823,226681079621]),
  (268786346011,[19,23,29,457],3,[231666653046,186244837698,189504783657,135905179203]),
  (272008406671,[19,29,967],11,[9816059857,269089309975,227083151412]),
  (272842580011,[19,23,1223],2,[248703580031,259725497064,26006029183]),
  (274613594179,[23,29,31,89],3,[139551754938,238837501365,226887233391,136782435049])
]

private def pchunk48 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (278196808891,[19,23,29,43],19,[191073112663,42313189314,75213245087,51705608048]),
  (293724072643,[19,23,29,227],2,[213225028552,114320322797,90944559530,246351494508]),
  (297382795711,[19,23,31,43],11,[101111270368,14002832087,63448375689,114506324778]),
  (307309894711,[23,31,37,251],7,[251105878462,146211499209,71339255054,263706874281]),
  (313780626391,[23,31,37,271],3,[186165188541,208443112986,118698727237,141394454424]),
  (314126502691,[23,31,863],3,[161131201783,29699443105,88795327188]),
  (322640788471,[19,29,31,37],7,[132561207858,48716543254,171917949343,9231952975]),
  (328769429231,[23,29,13873],19,[216765833995,183594233320,54780428954]),
  (329405411063,[23,29,31,271],7,[243272133941,158143949573,324466424017,134150959151]),
  (332758556131,[23,29,37,449],7,[18169178989,95774840989,137257378777,47711067216]),
  (343834787479,[23,29,37,79],6,[146144114654,204802086962,147028800925,224918754565]),
  (349548282799,[23,29,31,61],6,[61922574796,91014136707,249574606957,184544374271]),
  (354759107431,[19,29,13873],7,[151607219067,199829124054,58143128325]),
  (357520873711,[19,29,31,41],19,[88983849874,316321237391,351507951731,272207048072]),
  (358351351931,[29,31,863],11,[95095680020,345018957593,31583181915]),
  (359468273011,[19,29,37,449],19,[324992375744,322882450208,283059518616,271600833015]),
  (368301990967,[23,29,31,101],3,[80103315057,205382445296,176607281904,350931623229]),
  (394054084579,[23,29,37,107],2,[212600713841,942733809,325573656654,31533819972]),
  (397188421631,[23,29,31,101],11,[284837760028,251218266370,25302486621,312568461522]),
  (414372696739,[19,23,37,251],7,[181299934825,35542849754,171881024004,272260114872]),
  (415899121639,[23,29,31,197],12,[395554630403,136777905337,170492152327,51977593626]),
  (421868617171,[19,23,31,61],39,[336536318632,91729942860,120641119547,412654167448]),
  (436057323703,[19,23,29,337],11,[84939003292,37260893086,149616168234,213274831028]),
  (447390441499,[19,23,37,271],2,[330037918610,99966409314,197088799638,393427452676]),
  (459348219331,[19,23,29,71],10,[36088908619,114946190634,235174429703,55924879046]),
  (459746354299,[23,29,31,149],2,[140811247749,341191643391,230296803513,324237719060]),
  (463112404483,[23,29,31,127],11,[404108943011,408229561176,88134404465,146004347776]),
  (465285773291,[23,29,37,449],6,[304549531849,232716772622,394217917393,98992729227]),
  (482874376531,[19,23,29,821],3,[231005001964,256366606041,60162539317,14528965235]),
  (486339428191,[23,29,37,449],12,[222072158808,445392517574,404757772182,396496152468]),
  (507576841591,[19,23,29,863],6,[70567064650,12720034327,202002635624,324784519126]),
  (509783784511,[29,31,821],7,[273388426731,65312939527,221892726818]),
  (509996674903,[23,29,31,89],3,[326231269537,392588125049,472311447315,259397230903]),
  (523889020271,[29,37,1451],7,[391464137950,490464805936,7813232083]),
  (531921299911,[19,29,31,61],7,[477236987578,193625099094,56272396358,119485478648]),
  (532165732099,[19,23,11927],2,[464042257103,293708803857,156024800648]),
  (535862857531,[29,31,863],3,[329104115086,212613965016,339737809346]),
  (539729142811,[23,31,37,251],10,[43585009714,530941193621,12436270627,184263296156]),
  (552207345691,[23,29,1451],3,[125608750749,328649253065,241194583614]),
  (555839072647,[23,29,31,97],3,[255935770651,286765690994,131230445750,154929272099]),
  (591329961223,[19,23,29,457],5,[588019623061,553934430677,430404286175,94221554391]),
  (619121513011,[19,29,31,71],2,[185137757393,500363707147,375427638289,390168162073]),
  (684125308231,[19,29,31,863],6,[145894299610,622778836642,343670299705,276036873033]),
  (696491883907,[23,29,31,191],18,[447031103480,7117719398,552290216360,89066699144]),
  (706428884591,[23,29,2293],38,[320303198536,72268292329,259664294951]),
  (706590034459,[23,29,31,229],18,[696612091218,149096056385,671694103236,395496149191]),
  (708647065127,[23,29,31,53],5,[535040666959,155259415623,154226780044,492147054190]),
  (719127164471,[29,37,1451],11,[134225700043,587572666558,432909762416]),
  (723761768731,[19,29,31,83],2,[293962394865,620300430014,173643871383,533730534716]),
  (726762206171,[19,23,29,337],2,[510824147763,34694408375,725077090209,585898533794])
]

private def pchunk49 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (727748064187,[23,29,31,127],2,[75484236468,446097405598,420787249253,708111758587]),
  (731814728503,[23,29,37,107],10,[703900631648,259316067835,85362534580,300600364368]),
  (783184176391,[23,29,31,863],11,[708775232783,19433969284,688342931585,324841860770]),
  (788871261179,[23,29,31,59],2,[619968263150,638047235866,488528583341,72234264666]),
  (828151688911,[23,29,31,863],6,[476093942414,409693771410,753792927951,560701020994]),
  (838239997211,[23,29,31,163],2,[330496992385,125695463017,711583977407,690253042995]),
  (886942886831,[19,23,11927],7,[720388797758,247014948173,453351080454]),
  (905561000891,[23,29,31,149],6,[264258936892,682519271401,336573447212,327426255437]),
  (956960052907,[23,29,31,167],2,[696621756063,150405246056,716317973162,599607720210]),
  (1066854129727,[23,31,37,271],3,[938742715390,107838556699,203539454476,122679877328]),
  (1109768045387,[23,29,31,83],6,[812276520085,572197204743,835636951520,736204745343]),
  (1116669051499,[19,23,29,863],2,[252456394793,554532916374,1051965959160,85394379388]),
  (1127288272111,[19,23,31,163],3,[141668274991,65675193779,290652992146,572584150457]),
  (1161666957991,[29,37,1451],3,[727719686119,1151745989232,719836045712]),
  (1177650057431,[23,29,31,229],11,[578228243960,800898445001,47213040606,201476600350]),
  (1197285350171,[23,29,31,197],6,[904961675122,571050857292,677565448623,804936302041]),
  (1218731299787,[29,37,1451],7,[1208275872486,224515089066,890757777381]),
  (1320932883271,[19,23,31,191],39,[791258493083,1183069993489,843922243195,616717440056]),
  (1383698843671,[23,29,31,821],3,[248004326057,340963025957,27120791926,1129757646619]),
  (1552911223579,[23,29,31,271],7,[1510268652596,825959119026,1273621778611,612289216103]),
  (1556731423391,[23,29,31,163],7,[1555169055927,1393468631075,798268441487,886726989123]),
  (1583736284131,[19,23,31,229],2,[622386806946,229651088022,336746979166,1519083025003]),
  (1622716692871,[23,29,31,89],12,[698059221315,653466358278,1518121383483,1348119779894]),
  (1631891894179,[23,29,13873],37,[1603626430063,1095099172839,958863541432]),
  (1653554055847,[23,29,37,449],10,[1201093800666,1284149940717,521644484614,936182056033]),
  (1719173937391,[23,29,37,79],7,[462918982472,198354163869,1226583041016,845336234628]),
  (1768578867511,[23,29,31,97],3,[1127341501928,778350985888,773019014365,860604580603]),
  (1821933715603,[23,29,31,863],5,[285993080068,870653720965,1338059144635,479270374923]),
  (1841509954831,[23,29,31,101],12,[1581962888530,508950576058,1644461986866,1483393560720]),
  (1992234201959,[23,29,31,149],7,[143098751861,644906729190,182809159339,1306494853806]),
  (2180286618511,[19,23,29,337],3,[155757098081,2169670798234,1996075145897,29421228102]),
  (2187064392371,[23,29,31,229],11,[1880225381385,1096430261663,1963853868998,370415348619]),
  (2301386004611,[23,29,13873],7,[278373075421,1603242821551,1921739551753]),
  (2363125775011,[19,29,31,271],7,[698336147853,1434913976251,1627438339821,1944445006203]),
  (2534355284371,[23,29,31,139],2,[951153066751,1808203980203,709879670358,2012841958135]),
  (2660828660491,[19,23,11927],2,[862599185086,41249576371,781038862425]),
  (2967001315279,[19,23,29,2293],6,[1137784945481,743963854986,252095840919,1707549863310]),
  (3015022540531,[19,31,37,271],44,[2969757217971,2133981471849,95278322673,1447447106647]),
  (3146976417859,[23,29,31,863],2,[190366618352,2320588198690,2470779897734,1421028071694]),
  (3329304136159,[19,23,29,31,83],6,[910165219404,2844882993003,1755171698630,569322407180,2009235868739]),
  (3482459419531,[23,29,31,191],3,[1394485550553,722599261503,2730966070678,1361728999449]),
  (3633602810839,[19,23,31,37,71],3,[1017562471652,2637097692921,3563798957560,3494446419075,783944996579]),
  (3782182662259,[23,29,37,79],2,[3031924356078,3323691168055,2980992410786,2593064928174]),
  (3890873508523,[23,29,31,97],19,[3279504738204,1258632021599,3149490884317,3296382985428]),
  (4078063299311,[19,23,29,31,61],11,[945169176914,1825920469946,1938143513408,3817655272792,560747757358]),
  (4623034562147,[23,31,37,271],2,[1642457885156,3943390760615,2310621121828,4009549699352]),
  (4945002192131,[19,23,29,2293],6,[2459418941526,3492048087359,1279473196427,695468129216]),
  (6056004684731,[19,23,31,37,71],6,[694940461432,4463906880634,5146305741458,2201388286827,1361557236633]),
  (6256193353411,[19,23,29,967],2,[877898605760,2315804097067,3564082686974,2807138926682]),
  (6315244007983,[23,29,37,1451],6,[4687977854818,2828474034230,583914626754,1317638091151])
]

private def pchunk50 : List (ℕ × List ℕ × ℕ × List ℕ) := [
  (6698720370343,[23,29,31,167],5,[5223893295924,5478692477146,422967146172,508138569576]),
  (6810557263511,[23,29,37,1451],7,[1175117797382,163136691641,5147057492388,1162196438593]),
  (7165400908667,[23,29,37,449],2,[3642531543822,3801334404393,2847036252774,4802670134309]),
  (7525378390531,[19,29,31,863],7,[2285738434715,4349856591526,125641539068,7379547877019]),
  (7576010772331,[19,23,29,1171],7,[4059889687167,284563787260,1922754122107,2915573432193]),
  (7617952231891,[19,23,34147],2,[1049725686764,7432507239863,6746532713039]),
  (7902083311123,[23,29,31,197],3,[3894695401574,1840194948253,6790454955038,1757057186551]),
  (8145343776571,[19,23,29,1259],7,[4788551257250,1115558567826,6785780166531,1988006828916]),
  (9923954869687,[23,29,37,1451],3,[7191297479155,3060441878884,8689315027202,6142052159482]),
  (10133696162591,[19,23,29,37,127],7,[6142275180010,75355167841,972479772822,6773025665109,816853771866]),
  (10870378565047,[23,29,31,271],3,[3815834010728,10034357865100,10276627919283,2615467681549]),
  (12234189897931,[19,23,29,31,61],2,[351840216926,10899052137284,9007082535001,11776316638981,8498104061839]),
  (13869103686439,[23,31,37,271],22,[6465360519621,9949463573576,10640860616984,8394086872278]),
  (14835006576391,[19,23,29,2293],11,[12511369525385,1237607557059,13110149431252,288143039618]),
  (14969105672431,[23,29,31,821],7,[9793478022737,5810502210454,3971764204442,9476334967558]),
  (16646520680791,[19,23,29,31,83],3,[16119078940682,9109387462817,15402567896256,10995869672610,10938135374012]),
  (17849883621571,[19,23,29,31,89],12,[16320249977116,4424497366835,16499761506957,7682172634974,1019732916594]),
  (17950810835959,[23,29,13873],3,[3367739875051,13203023633919,15517513947349]),
  (18117297608411,[23,29,31,271],2,[2454935071178,4362902124232,13508920198167,4715428191290]),
  (18168014054191,[19,23,31,37,71],35,[13010504761421,11584452310277,6446884761869,3084564685716,3943418003948]),
  (18910913311291,[19,23,29,37,79],12,[4876614649901,15037323909262,13881739828519,13991945224017,14114518595517]),
  (25613515497571,[19,23,29,37,107],2,[1707374196464,8967514255888,22925592403155,25577940017514,16973241511706]),
  (27877908128071,[19,23,29,31,139],7,[17910138330441,12724527351139,13201682000754,7324118758850,20661089665048]),
  (30401088487771,[19,23,29,37,127],11,[241094561338,98144860646,12726783059567,14709666076971,6792276596069]),
  (31576220039911,[23,29,37,1451],12,[16915803299119,14137961832127,4303786157221,8659487596979]),
  (32691359891191,[19,23,29,31,163],3,[22477366365935,28257062243953,6179495413388,10970385299384,20369015568568]),
  (34616740596439,[23,29,31,863],3,[15156921618633,5442625893330,11092348004776,16553594807614]),
  (64227767994391,[19,23,31,37,251],3,[17897776282806,13335902691004,6809693515303,7303685401796,42094536211865]),
  (69345518432191,[19,23,31,37,271],3,[8209030551704,23788771915158,18911250873282,57408402897910,7388013765586]),
  (89754054179791,[19,23,29,13873],14,[26209006565875,61652803564028,58995201221679,11375394136011]),
  (107481013629991,[23,29,37,449],3,[100025653871498,25086612431747,95420426016352,101418947819427]),
  (164660162396731,[23,29,31,821],10,[145109753712721,62535771714272,12595332061165,139195387305721]),
  (347338420439011,[23,29,37,1451],19,[81423205431700,337257127990236,165681602110538,155189110915904])
]
private theorem ok_pgrp0 : (checkPrimeChunk primeTree 6 0 pchunk0 && checkPrimeChunk primeTree 6 50 pchunk1 && checkPrimeChunk primeTree 6 100 pchunk2 && checkPrimeChunk primeTree 6 150 pchunk3 && checkPrimeChunk primeTree 6 200 pchunk4 && checkPrimeChunk primeTree 6 250 pchunk5 && checkPrimeChunk primeTree 6 300 pchunk6 && checkPrimeChunk primeTree 6 350 pchunk7 && checkPrimeChunk primeTree 6 400 pchunk8 && checkPrimeChunk primeTree 6 450 pchunk9) = true := by decide +kernel
private theorem ok_pgrp1 : (checkPrimeChunk primeTree 6 500 pchunk10 && checkPrimeChunk primeTree 6 550 pchunk11 && checkPrimeChunk primeTree 6 600 pchunk12 && checkPrimeChunk primeTree 6 650 pchunk13 && checkPrimeChunk primeTree 6 700 pchunk14 && checkPrimeChunk primeTree 6 750 pchunk15 && checkPrimeChunk primeTree 6 800 pchunk16 && checkPrimeChunk primeTree 6 850 pchunk17 && checkPrimeChunk primeTree 6 900 pchunk18 && checkPrimeChunk primeTree 6 950 pchunk19) = true := by decide +kernel
private theorem ok_pgrp2 : (checkPrimeChunk primeTree 6 1000 pchunk20 && checkPrimeChunk primeTree 6 1050 pchunk21 && checkPrimeChunk primeTree 6 1100 pchunk22 && checkPrimeChunk primeTree 6 1150 pchunk23 && checkPrimeChunk primeTree 6 1200 pchunk24 && checkPrimeChunk primeTree 6 1250 pchunk25 && checkPrimeChunk primeTree 6 1300 pchunk26 && checkPrimeChunk primeTree 6 1350 pchunk27 && checkPrimeChunk primeTree 6 1400 pchunk28 && checkPrimeChunk primeTree 6 1450 pchunk29) = true := by decide +kernel
private theorem ok_pgrp3 : (checkPrimeChunk primeTree 6 1500 pchunk30 && checkPrimeChunk primeTree 6 1550 pchunk31 && checkPrimeChunk primeTree 6 1600 pchunk32 && checkPrimeChunk primeTree 6 1650 pchunk33 && checkPrimeChunk primeTree 6 1700 pchunk34 && checkPrimeChunk primeTree 6 1750 pchunk35 && checkPrimeChunk primeTree 6 1800 pchunk36 && checkPrimeChunk primeTree 6 1850 pchunk37 && checkPrimeChunk primeTree 6 1900 pchunk38 && checkPrimeChunk primeTree 6 1950 pchunk39) = true := by decide +kernel
private theorem ok_pgrp4 : (checkPrimeChunk primeTree 6 2000 pchunk40 && checkPrimeChunk primeTree 6 2050 pchunk41 && checkPrimeChunk primeTree 6 2100 pchunk42 && checkPrimeChunk primeTree 6 2150 pchunk43 && checkPrimeChunk primeTree 6 2200 pchunk44 && checkPrimeChunk primeTree 6 2250 pchunk45 && checkPrimeChunk primeTree 6 2300 pchunk46 && checkPrimeChunk primeTree 6 2350 pchunk47 && checkPrimeChunk primeTree 6 2400 pchunk48 && checkPrimeChunk primeTree 6 2450 pchunk49) = true := by decide +kernel
private theorem ok_pgrp5 : (checkPrimeChunk primeTree 6 2500 pchunk50) = true := by decide +kernel

private theorem primeTree_prime : ∀ i < 2533, (primeTree.get 6 i).Prime := by
  intro i hi
  have hg0 := ok_pgrp0
  simp only [Bool.and_eq_true] at hg0
  have hg1 := ok_pgrp1
  simp only [Bool.and_eq_true] at hg1
  have hg2 := ok_pgrp2
  simp only [Bool.and_eq_true] at hg2
  have hg3 := ok_pgrp3
  simp only [Bool.and_eq_true] at hg3
  have hg4 := ok_pgrp4
  simp only [Bool.and_eq_true] at hg4
  have hg5 := ok_pgrp5
  by_cases h0 : i < 50
  · exact checkPrimeChunk_sound primeTree 6 0 pchunk0 hg0.1.1.1.1.1.1.1.1.1 i (by omega) h0
  by_cases h1 : i < 100
  · exact checkPrimeChunk_sound primeTree 6 50 pchunk1 hg0.1.1.1.1.1.1.1.1.2 i (by omega) h1
  by_cases h2 : i < 150
  · exact checkPrimeChunk_sound primeTree 6 100 pchunk2 hg0.1.1.1.1.1.1.1.2 i (by omega) h2
  by_cases h3 : i < 200
  · exact checkPrimeChunk_sound primeTree 6 150 pchunk3 hg0.1.1.1.1.1.1.2 i (by omega) h3
  by_cases h4 : i < 250
  · exact checkPrimeChunk_sound primeTree 6 200 pchunk4 hg0.1.1.1.1.1.2 i (by omega) h4
  by_cases h5 : i < 300
  · exact checkPrimeChunk_sound primeTree 6 250 pchunk5 hg0.1.1.1.1.2 i (by omega) h5
  by_cases h6 : i < 350
  · exact checkPrimeChunk_sound primeTree 6 300 pchunk6 hg0.1.1.1.2 i (by omega) h6
  by_cases h7 : i < 400
  · exact checkPrimeChunk_sound primeTree 6 350 pchunk7 hg0.1.1.2 i (by omega) h7
  by_cases h8 : i < 450
  · exact checkPrimeChunk_sound primeTree 6 400 pchunk8 hg0.1.2 i (by omega) h8
  by_cases h9 : i < 500
  · exact checkPrimeChunk_sound primeTree 6 450 pchunk9 hg0.2 i (by omega) h9
  by_cases h10 : i < 550
  · exact checkPrimeChunk_sound primeTree 6 500 pchunk10 hg1.1.1.1.1.1.1.1.1.1 i (by omega) h10
  by_cases h11 : i < 600
  · exact checkPrimeChunk_sound primeTree 6 550 pchunk11 hg1.1.1.1.1.1.1.1.1.2 i (by omega) h11
  by_cases h12 : i < 650
  · exact checkPrimeChunk_sound primeTree 6 600 pchunk12 hg1.1.1.1.1.1.1.1.2 i (by omega) h12
  by_cases h13 : i < 700
  · exact checkPrimeChunk_sound primeTree 6 650 pchunk13 hg1.1.1.1.1.1.1.2 i (by omega) h13
  by_cases h14 : i < 750
  · exact checkPrimeChunk_sound primeTree 6 700 pchunk14 hg1.1.1.1.1.1.2 i (by omega) h14
  by_cases h15 : i < 800
  · exact checkPrimeChunk_sound primeTree 6 750 pchunk15 hg1.1.1.1.1.2 i (by omega) h15
  by_cases h16 : i < 850
  · exact checkPrimeChunk_sound primeTree 6 800 pchunk16 hg1.1.1.1.2 i (by omega) h16
  by_cases h17 : i < 900
  · exact checkPrimeChunk_sound primeTree 6 850 pchunk17 hg1.1.1.2 i (by omega) h17
  by_cases h18 : i < 950
  · exact checkPrimeChunk_sound primeTree 6 900 pchunk18 hg1.1.2 i (by omega) h18
  by_cases h19 : i < 1000
  · exact checkPrimeChunk_sound primeTree 6 950 pchunk19 hg1.2 i (by omega) h19
  by_cases h20 : i < 1050
  · exact checkPrimeChunk_sound primeTree 6 1000 pchunk20 hg2.1.1.1.1.1.1.1.1.1 i (by omega) h20
  by_cases h21 : i < 1100
  · exact checkPrimeChunk_sound primeTree 6 1050 pchunk21 hg2.1.1.1.1.1.1.1.1.2 i (by omega) h21
  by_cases h22 : i < 1150
  · exact checkPrimeChunk_sound primeTree 6 1100 pchunk22 hg2.1.1.1.1.1.1.1.2 i (by omega) h22
  by_cases h23 : i < 1200
  · exact checkPrimeChunk_sound primeTree 6 1150 pchunk23 hg2.1.1.1.1.1.1.2 i (by omega) h23
  by_cases h24 : i < 1250
  · exact checkPrimeChunk_sound primeTree 6 1200 pchunk24 hg2.1.1.1.1.1.2 i (by omega) h24
  by_cases h25 : i < 1300
  · exact checkPrimeChunk_sound primeTree 6 1250 pchunk25 hg2.1.1.1.1.2 i (by omega) h25
  by_cases h26 : i < 1350
  · exact checkPrimeChunk_sound primeTree 6 1300 pchunk26 hg2.1.1.1.2 i (by omega) h26
  by_cases h27 : i < 1400
  · exact checkPrimeChunk_sound primeTree 6 1350 pchunk27 hg2.1.1.2 i (by omega) h27
  by_cases h28 : i < 1450
  · exact checkPrimeChunk_sound primeTree 6 1400 pchunk28 hg2.1.2 i (by omega) h28
  by_cases h29 : i < 1500
  · exact checkPrimeChunk_sound primeTree 6 1450 pchunk29 hg2.2 i (by omega) h29
  by_cases h30 : i < 1550
  · exact checkPrimeChunk_sound primeTree 6 1500 pchunk30 hg3.1.1.1.1.1.1.1.1.1 i (by omega) h30
  by_cases h31 : i < 1600
  · exact checkPrimeChunk_sound primeTree 6 1550 pchunk31 hg3.1.1.1.1.1.1.1.1.2 i (by omega) h31
  by_cases h32 : i < 1650
  · exact checkPrimeChunk_sound primeTree 6 1600 pchunk32 hg3.1.1.1.1.1.1.1.2 i (by omega) h32
  by_cases h33 : i < 1700
  · exact checkPrimeChunk_sound primeTree 6 1650 pchunk33 hg3.1.1.1.1.1.1.2 i (by omega) h33
  by_cases h34 : i < 1750
  · exact checkPrimeChunk_sound primeTree 6 1700 pchunk34 hg3.1.1.1.1.1.2 i (by omega) h34
  by_cases h35 : i < 1800
  · exact checkPrimeChunk_sound primeTree 6 1750 pchunk35 hg3.1.1.1.1.2 i (by omega) h35
  by_cases h36 : i < 1850
  · exact checkPrimeChunk_sound primeTree 6 1800 pchunk36 hg3.1.1.1.2 i (by omega) h36
  by_cases h37 : i < 1900
  · exact checkPrimeChunk_sound primeTree 6 1850 pchunk37 hg3.1.1.2 i (by omega) h37
  by_cases h38 : i < 1950
  · exact checkPrimeChunk_sound primeTree 6 1900 pchunk38 hg3.1.2 i (by omega) h38
  by_cases h39 : i < 2000
  · exact checkPrimeChunk_sound primeTree 6 1950 pchunk39 hg3.2 i (by omega) h39
  by_cases h40 : i < 2050
  · exact checkPrimeChunk_sound primeTree 6 2000 pchunk40 hg4.1.1.1.1.1.1.1.1.1 i (by omega) h40
  by_cases h41 : i < 2100
  · exact checkPrimeChunk_sound primeTree 6 2050 pchunk41 hg4.1.1.1.1.1.1.1.1.2 i (by omega) h41
  by_cases h42 : i < 2150
  · exact checkPrimeChunk_sound primeTree 6 2100 pchunk42 hg4.1.1.1.1.1.1.1.2 i (by omega) h42
  by_cases h43 : i < 2200
  · exact checkPrimeChunk_sound primeTree 6 2150 pchunk43 hg4.1.1.1.1.1.1.2 i (by omega) h43
  by_cases h44 : i < 2250
  · exact checkPrimeChunk_sound primeTree 6 2200 pchunk44 hg4.1.1.1.1.1.2 i (by omega) h44
  by_cases h45 : i < 2300
  · exact checkPrimeChunk_sound primeTree 6 2250 pchunk45 hg4.1.1.1.1.2 i (by omega) h45
  by_cases h46 : i < 2350
  · exact checkPrimeChunk_sound primeTree 6 2300 pchunk46 hg4.1.1.1.2 i (by omega) h46
  by_cases h47 : i < 2400
  · exact checkPrimeChunk_sound primeTree 6 2350 pchunk47 hg4.1.1.2 i (by omega) h47
  by_cases h48 : i < 2450
  · exact checkPrimeChunk_sound primeTree 6 2400 pchunk48 hg4.1.2 i (by omega) h48
  by_cases h49 : i < 2500
  · exact checkPrimeChunk_sound primeTree 6 2450 pchunk49 hg4.2 i (by omega) h49
  by_cases h50 : i < 2533
  · exact checkPrimeChunk_sound primeTree 6 2500 pchunk50 hg5 i (by omega) h50
  omega
private def ps_0 : List ℕ := [7]
private def ent_0 : Bool := checkEntryFast primeTree 6 2533 0 ps_0 (0,0) [] []
private def ps_2 : List ℕ := [5,23]
private def ent_2 : Bool := checkEntryFast primeTree 6 2533 2 ps_2 (0,0) [(1,(1,6),(1,2))] []
private def ps_3 : List ℕ := [5]
private def ent_3 : Bool := checkEntryFast primeTree 6 2533 3 ps_3 (1,2) [(0,(1,0),(1,2))] []
private def ps_4 : List ℕ := [3,29]
private def ent_4 : Bool := checkEntryFast primeTree 6 2533 4 ps_4 (0,0) [(1,(1,7),(1,1))] []
private def ps_5 : List ℕ := [5,11]
private def ent_5 : Bool := checkEntryFast primeTree 6 2533 5 ps_5 (0,0) [(0,(1,0),(0,0)),(1,(1,3),(1,2))] []
private def ps_6 : List ℕ := [3,7]
private def ent_6 : Bool := checkEntryFast primeTree 6 2533 6 ps_6 (1,5) [(0,(1,0),(1,5))] []
private def ps_7 : List ℕ := [3,5]
private def ent_7 : Bool := checkEntryFast primeTree 6 2533 7 ps_7 (1,4) [(0,(1,0),(1,4)),(1,(1,2),(1,1))] []
private def ps_8 : List ℕ := [3,11,23]
private def ent_8 : Bool := checkEntryFast primeTree 6 2533 8 ps_8 (0,0) [(1,(1,6),(1,8)),(2,(1,3),(1,15)),(3,(0,0),(1,1))] []
private def ps_9 : List ℕ := [3,5,7,23]
private def ent_9 : Bool := checkEntryFast primeTree 6 2533 9 ps_9 (1,91) [(0,(1,0),(1,91)),(1,(1,6),(1,19)),(4,(1,2),(1,44)),(6,(1,9),(1,15))] []
private def ps_10 : List ℕ := [3,7,17,37]
private def ent_10 : Bool := checkEntryFast primeTree 6 2533 10 ps_10 (0,0) [(3,(1,48),(1,5)),(6,(1,21),(1,20)),(7,(1,119),(1,1))] []
private def ps_11 : List ℕ := [3,5,7]
private def ent_11 : Bool := checkEntryFast primeTree 6 2533 11 ps_11 (1,19) [(0,(1,0),(1,19)),(2,(1,2),(1,5)),(3,(1,9),(1,1))] []
private def ps_12 : List ℕ := [3,5,7,11,251]
private def ent_12 : Bool := checkEntryFast primeTree 6 2533 12 ps_12 (0,569) [(1,(1,32),(1,65)),(2,(1,3),(1,251)),(8,(1,2),(1,324)),(11,(1,194),(1,5)),(12,(1,9),(1,157))] [(0,1,569)]
private def ps_13 : List ℕ := [3,5,7,11]
private def ent_13 : Bool := checkEntryFast primeTree 6 2533 13 ps_13 (1,65) [(0,(1,0),(1,65)),(1,(1,3),(1,19)),(4,(1,2),(1,30)),(5,(0,0),(1,5)),(6,(1,9),(1,8))] []
private def ps_14 : List ℕ := [3,5,7,11,13]
private def ent_14 : Bool := checkEntryFast primeTree 6 2533 14 ps_14 (0,0) [(2,(1,3),(1,72)),(7,(1,61),(1,4)),(8,(1,2),(1,101)),(9,(1,14),(1,30)),(10,(0,0),(1,33)),(12,(1,9),(1,42)),(13,(1,43),(1,8))] []
private def ps_15 : List ℕ := [3,5,7,13]
private def ent_15 : Bool := checkEntryFast primeTree 6 2533 15 ps_15 (1,72) [(0,(1,0),(1,72)),(4,(1,2),(1,33)),(5,(1,14),(1,5)),(6,(1,9),(1,10)),(7,(1,43),(1,1))] []
private def ps_16 : List ℕ := [3,5,7,11,419]
private def ent_16 : Bool := checkEntryFast primeTree 6 2533 16 ps_16 (0,103) [(1,(1,41),(1,65)),(2,(1,3),(1,295)),(5,(1,100),(1,23)),(10,(0,0),(1,164)),(11,(1,235),(1,5)),(15,(1,425),(1,1))] [(0,1,103)]
private def ps_17 : List ℕ := [3,5,7,11,2351]
private def ent_17 : Bool := checkEntryFast primeTree 6 2533 17 ps_17 (1,856) [(0,(1,0),(1,856)),(1,(1,90),(1,65)),(2,(1,3),(1,477)),(11,(1,398),(1,5)),(12,(1,9),(1,348)),(15,(1,659),(1,1))] []
private def ps_18 : List ℕ := [3,5,7,11,13,113]
private def ent_18 : Bool := checkEntryFast primeTree 6 2533 18 ps_18 (0,223) [(3,(1,76),(1,65)),(4,(1,3),(1,418)),(14,(1,61),(1,82)),(23,(1,352),(1,5)),(26,(1,43),(1,113)),(29,(1,294),(1,10)),(31,(1,581),(1,1))] [(0,1,223),(11,0,131),(16,1,173)]
private def ps_19 : List ℕ := [3,5,7,11,21341]
private def ent_19 : Bool := checkEntryFast primeTree 6 2533 19 ps_19 (1,1288) [(0,(1,0),(1,1288)),(1,(1,230),(1,65)),(2,(1,3),(1,816)),(8,(1,2),(1,955)),(10,(0,0),(1,554)),(11,(1,709),(1,5)),(15,(1,1072),(1,1))] []
private def ps_20 : List ℕ := [3,5,7,11,13,71]
private def ent_20 : Bool := checkEntryFast primeTree 6 2533 20 ps_20 (0,0) [(3,(1,58),(1,65)),(11,(1,142),(1,23)),(14,(1,61),(1,63)),(16,(1,2),(1,460)),(18,(1,14),(1,213)),(20,(0,0),(1,222)),(23,(1,308),(1,5)),(24,(1,9),(1,261)),(25,(0,0),(1,42))] []
private def ps_21 : List ℕ := [3,5,7,11,13,31]
private def ent_21 : Bool := checkEntryFast primeTree 6 2533 21 ps_21 (1,559) [(0,(1,0),(1,559)),(4,(1,3),(1,291)),(5,(1,38),(1,72)),(7,(1,120),(1,19)),(14,(1,61),(0,0)),(16,(1,2),(1,362)),(17,(1,22),(1,101)),(18,(1,14),(1,148)),(20,(0,0),(1,158)),(27,(1,197),(1,8))] []
private def ps_22 : List ℕ := [3,5,7,11,13,17,229]
private def ent_22 : Bool := checkEntryFast primeTree 6 2533 22 ps_22 (0,0) [(6,(1,29),(1,485)),(9,(1,94),(1,237)),(23,(1,527),(1,23)),(28,(1,61),(1,325)),(32,(1,2),(1,1132)),(40,(0,0),(1,690)),(43,(1,461),(1,33)),(47,(1,863),(1,5)),(52,(1,43),(1,396)),(53,(1,376),(1,47))] [(7,0,127),(18,1,919),(36,1,193),(63,0,101)]
private def ps_23 : List ℕ := [3,5,7,11,13,2141]
private def ent_23 : Bool := checkEntryFast primeTree 6 2533 23 ps_23 (1,1337) [(0,(1,0),(1,1337)),(3,(1,256),(1,65)),(4,(1,3),(1,871)),(11,(1,451),(1,23)),(14,(1,61),(1,267)),(16,(1,2),(1,1009)),(20,(0,0),(1,589)),(23,(1,753),(1,5)),(24,(1,9),(1,663)),(26,(1,43),(1,340))] [(18,1,263)]
private def ps_24 : List ℕ := [3,5,7,11,13,17,19]
private def ent_24 : Bool := checkEntryFast primeTree 6 2533 24 ps_24 (0,347) [(6,(1,29),(1,232)),(9,(1,26),(1,237)),(23,(1,257),(1,23)),(32,(1,2),(1,674)),(33,(1,18),(1,310)),(43,(1,218),(1,33)),(47,(1,471),(1,5)),(52,(1,43),(1,178)),(53,(1,160),(1,47)),(63,(1,764),(1,1))] [(0,1,347),(8,1,593)]
private def ps_25 : List ℕ := [3,5,7,11,13,17,167]
private def ent_25 : Bool := checkEntryFast primeTree 6 2533 25 ps_25 (1,1390) [(0,(1,0),(1,1390)),(6,(1,29),(1,447)),(11,(1,262),(1,72)),(17,(1,66),(1,279)),(36,(1,14),(1,607)),(39,(1,439),(1,30)),(41,(1,167),(1,124)),(42,(1,59),(1,302)),(48,(1,9),(1,716)),(55,(1,728),(1,8)),(57,(1,332),(1,50)),(61,(1,650),(1,12))] []
private def ps_26 : List ℕ := [3,5,7,11,13,17,19,59]
private def ent_26 : Bool := checkEntryFast primeTree 6 2533 26 ps_26 (0,0) [(18,(1,26),(1,737)),(21,(1,181),(1,247)),(31,(1,859),(1,19)),(41,(1,131),(1,312)),(46,(1,257),(1,173)),(58,(1,221),(1,204)),(64,(1,2),(1,1453)),(66,(1,18),(1,875)),(79,(1,720),(1,30)),(83,(1,330),(1,124)),(84,(1,59),(1,507)),(103,(1,612),(1,42)),(123,(1,981),(1,12))] [(6,1,293),(11,1,173),(38,1,127),(61,0,1063),(71,0,149),(77,0,101),(80,1,139),(111,0,137),(115,0,109)]
private def ps_27 : List ℕ := [3,5,7,11,13,5573]
private def ent_27 : Bool := checkEntryFast primeTree 6 2533 27 ps_27 (1,1508) [(0,(1,0),(1,1508)),(3,(1,342),(1,65)),(4,(1,3),(1,1046)),(11,(1,567),(1,23)),(14,(1,61),(1,357)),(16,(1,2),(1,1197)),(18,(1,14),(1,727)),(23,(1,920),(1,5)),(26,(1,43),(1,438)),(29,(1,805),(1,10)),(31,(1,1308),(1,1))] []
private def ps_28 : List ℕ := [3,5,7,11,13,17,19,83]
private def ent_28 : Bool := checkEntryFast primeTree 6 2533 28 ps_28 (0,21757) [(16,(1,3),(1,1361)),(35,(1,182),(1,279)),(41,(1,154),(1,312)),(58,(1,221),(1,229)),(61,(1,741),(1,34)),(63,(1,1301),(1,4)),(71,(1,405),(1,101)),(79,(1,775),(1,30)),(84,(1,59),(1,549)),(86,(1,218),(1,233)),(89,(1,326),(1,146)),(103,(1,666),(1,42)),(111,(1,1141),(1,8)),(126,(1,764),(1,31))] [(0,1,21757),(1,1,347),(6,1,1087),(11,1,173),(12,1,157),(36,1,2081),(38,1,103),(72,1,137),(123,0,367),(124,0,379)]
private def ps_29 : List ℕ := [3,5,7,11,13,17,2099]
private def ent_29 : Bool := checkEntryFast primeTree 6 2533 29 ps_29 (1,1821) [(0,(1,0),(1,1821)),(17,(1,201),(1,279)),(18,(1,21),(1,940)),(28,(1,61),(1,575)),(31,(1,1353),(1,4)),(32,(1,2),(1,1555)),(35,(1,434),(1,101)),(39,(1,825),(1,30)),(40,(0,0),(1,1103)),(41,(1,389),(1,124)),(51,(1,722),(1,42)),(52,(1,43),(1,712)),(55,(1,1193),(1,8)),(57,(1,642),(1,50))] [(6,1,1381),(15,0,107),(61,0,4261)]
private def ps_30 : List ℕ := [3,5,7,11,13,17,19,271]
private def ent_30 : Bool := checkEntryFast primeTree 6 2533 30 ps_30 (0,34313) [(12,(1,29),(1,994)),(13,(1,327),(1,232)),(15,(1,701),(1,65)),(18,(1,26),(1,1004)),(19,(1,320),(1,237)),(46,(1,257),(1,298)),(64,(1,2),(1,1708)),(65,(1,71),(1,674)),(80,(0,0),(1,1278)),(94,(1,471),(1,136)),(105,(1,394),(1,178)),(106,(1,160),(1,416)),(126,(1,764),(1,56)),(127,(1,1795),(1,1))] [(0,1,34313),(16,1,101),(36,1,701),(47,0,127),(72,1,2633),(95,0,9689),(117,0,499)]
private def ps_31 : List ℕ := [3,5,7,11,13,17,19,31]
private def ent_31 : Bool := checkEntryFast primeTree 6 2533 31 ps_31 (1,1615) [(0,(1,0),(1,1615)),(6,(1,37),(1,559)),(12,(1,29),(1,615)),(15,(1,400),(1,65)),(19,(1,143),(1,237)),(47,(1,661),(1,23)),(64,(1,2),(1,1321)),(65,(1,22),(1,674)),(66,(1,18),(1,760)),(72,(1,14),(1,824)),(86,(1,218),(1,158)),(87,(1,576),(1,33)),(94,(1,471),(1,49)),(105,(1,197),(1,178)),(107,(1,489),(1,47))] [(16,1,113),(17,1,593),(18,1,613),(119,0,821),(127,0,199)]
private def ps_32 : List ℕ := [3,5,7,11,13,17,19,229]
private def ent_32 : Bool := checkEntryFast primeTree 6 2533 32 ps_32 (0,2339) [(16,(1,3),(1,1544)),(19,(1,305),(1,237)),(36,(1,21),(1,1094)),(45,(1,527),(1,104)),(46,(1,257),(1,281)),(58,(1,221),(1,325)),(64,(1,2),(1,1683)),(66,(1,18),(1,1132)),(94,(1,471),(1,127)),(95,(1,1435),(1,5)),(104,(1,43),(1,836)),(105,(1,376),(1,178)),(106,(1,160),(1,396)),(127,(1,1772),(1,1))] [(0,1,2339),(12,1,2161),(13,0,127),(15,0,149),(17,1,593),(38,1,919),(87,0,211),(119,0,1973),(124,0,379)]
private def ps_33 : List ℕ := [3,5,7,11,13,17,8923]
private def ent_33 : Bool := checkEntryFast primeTree 6 2533 33 ps_33 (1,2037) [(0,(1,0),(1,2037)),(7,(1,793),(1,65)),(8,(1,3),(1,1669)),(9,(1,369),(1,237)),(13,(1,725),(1,84)),(18,(1,21),(1,1228)),(28,(1,61),(1,819)),(32,(1,2),(1,1798)),(33,(1,297),(1,310)),(42,(1,59),(1,835)),(47,(1,1558),(1,5)),(48,(1,9),(1,1473)),(52,(1,43),(1,957)),(63,(1,1889),(1,1))] [(36,1,809),(40,1,1579),(43,0,401)]
private def ps_34 : List ℕ := [3,5,7,11,13,17,19,347]
private def ent_34 : Bool := checkEntryFast primeTree 6 2533 34 ps_34 (0,0) [(6,(1,37),(1,967)),(12,(1,29),(1,1048)),(16,(1,3),(1,1618)),(18,(1,26),(1,1066)),(50,(1,75),(1,703)),(56,(1,61),(1,772)),(61,(1,993),(1,34)),(63,(1,1563),(1,4)),(71,(1,579),(1,101)),(84,(1,59),(1,781)),(86,(1,218),(1,365)),(89,(1,478),(1,146)),(96,(1,9),(1,1417)),(103,(1,915),(1,42)),(104,(1,43),(1,907)),(111,(1,1428),(1,8)),(126,(1,764),(1,62))] [(35,0,241),(46,1,307),(72,1,2791),(79,0,457),(80,1,3571)]
private def ps_35 : List ℕ := [3,5,7,11,13,17,19,2417]
private def ent_35 : Bool := checkEntryFast primeTree 6 2533 35 ps_35 (1,2208) [(0,(1,0),(1,2208)),(6,(1,37),(1,1358)),(12,(1,29),(1,1438)),(23,(1,1084),(1,72)),(31,(1,1561),(1,19)),(36,(1,21),(1,1536)),(38,(1,89),(1,964)),(46,(1,257),(1,540)),(53,(1,882),(1,112)),(61,(1,1379),(1,34)),(77,(1,854),(1,118)),(80,(0,0),(1,1673)),(83,(1,843),(1,124)),(84,(1,59),(1,1148)),(96,(1,9),(1,1756)),(115,(1,1209),(1,50)),(126,(1,764),(1,152))] [(16,1,251),(50,1,239),(56,1,2551),(63,0,139),(64,1,29921),(72,1,181),(79,0,163),(89,0,179),(111,0,10009)]
private def ps_36 : List ℕ := [3,5,7,11,13,17,19,23,71]
private def ent_36 : Bool := checkEntryFast primeTree 6 2533 36 ps_36 (0,293) [(2,(1,6),(1,1761)),(17,(1,58),(1,1083)),(24,(1,29),(1,1354)),(45,(1,479),(1,263)),(55,(1,935),(1,84)),(76,(1,89),(1,898)),(91,(1,844),(1,104)),(100,(1,75),(1,975)),(109,(1,778),(1,121)),(122,(1,538),(1,226)),(125,(1,1264),(1,39)),(132,(1,18),(1,1506)),(137,(1,139),(1,732)),(144,(1,14),(1,1577)),(175,(1,1315),(1,33)),(206,(1,481),(1,261)),(215,(1,1173),(1,47)),(235,(1,1120),(1,52))] [(0,1,293),(5,1,3209),(34,1,107),(36,1,1543),(57,0,109),(72,1,1487),(92,1,347),(105,1,131),(110,0,977),(112,1,101),(116,1,499),(126,0,2689),(157,0,641),(162,1,383),(168,1,251),(188,1,107),(191,0,3517),(192,1,2003),(193,1,467),(248,0,379)]
private def ps_37 : List ℕ := [3,5,7,11,13,17,19,1759]
private def ent_37 : Bool := checkEntryFast primeTree 6 2533 37 ps_37 (1,2183) [(0,(1,0),(1,2183)),(12,(1,29),(1,1369)),(13,(1,535),(1,232)),(15,(1,1041),(1,65)),(19,(1,531),(1,237)),(27,(1,947),(1,84)),(36,(1,21),(1,1486)),(45,(1,857),(1,104)),(46,(1,257),(1,499)),(50,(1,75),(1,990)),(56,(1,61),(1,1082)),(64,(1,2),(1,2004)),(66,(1,18),(1,1519)),(105,(1,641),(1,178)),(117,(1,1130),(1,52)),(119,(1,1679),(1,10)),(127,(1,2061),(1,1))] [(6,1,3727),(16,1,3019),(17,1,593),(80,1,101),(95,0,2467),(96,1,3181),(106,1,383),(107,0,2417),(124,0,379)]
private def ps_38 : List ℕ := [3,5,7,11,13,17,19,23,29]
private def ent_38 : Bool := checkEntryFast primeTree 6 2533 38 ps_38 (0,331) [(12,(1,37),(1,1107)),(21,(1,149),(1,555)),(34,(0,0),(1,1150)),(39,(1,410),(1,237)),(41,(1,132),(1,593)),(95,(1,1237),(1,23)),(100,(1,75),(1,812)),(112,(1,61),(1,885)),(128,(1,2),(1,1856)),(137,(1,93),(1,732)),(138,(1,85),(1,770)),(172,(1,218),(1,436)),(211,(1,505),(1,178)),(215,(1,987),(1,47)),(217,(1,468),(1,198)),(235,(1,931),(1,52)),(252,(1,764),(1,86)),(255,(1,1943),(1,1))] [(0,1,331),(1,1,317),(2,1,16007),(5,1,3209),(18,1,2671),(24,1,593),(32,1,1669),(58,1,251),(92,1,103),(110,0,977),(144,1,2203),(160,1,10091),(162,1,1033),(175,0,181),(191,0,1093),(192,1,5483),(201,1,211),(206,1,149),(245,0,1213),(248,0,379)]
private def ps_39 : List ℕ := [3,5,7,11,13,17,19,691]
private def ent_39 : Bool := checkEntryFast primeTree 6 2533 39 ps_39 (1,2079) [(0,(1,0),(1,2079)),(13,(1,417),(1,232)),(15,(1,870),(1,65)),(16,(1,3),(1,1740)),(18,(1,26),(1,1192)),(19,(1,413),(1,237)),(50,(1,75),(1,821)),(58,(1,221),(1,430)),(64,(1,2),(1,1862)),(65,(1,108),(1,674)),(86,(1,218),(1,445)),(87,(1,1143),(1,33)),(94,(1,471),(1,199)),(95,(1,1625),(1,5)),(105,(1,515),(1,178)),(117,(1,941),(1,52)),(127,(1,1948),(1,1))] [(6,1,2953),(12,1,4937),(36,1,313),(38,1,619),(47,0,113),(56,1,1567),(66,1,107),(72,1,8291),(104,1,1511)]
private def ps_40 : List ℕ := [3,5,7,11,13,17,19,23,37]
private def ent_40 : Bool := checkEntryFast primeTree 6 2533 40 ps_40 (0,101) [(2,(1,6),(1,1642)),(9,(1,48),(1,1014)),(12,(1,37),(1,1149)),(47,(1,876),(1,72)),(63,(1,1371),(1,19)),(71,(1,386),(1,279)),(76,(1,89),(1,782)),(83,(1,347),(1,312)),(93,(1,694),(1,116)),(107,(1,696),(1,112)),(116,(1,221),(1,463)),(128,(1,2),(1,1899)),(138,(1,85),(1,803)),(143,(1,738),(1,101)),(172,(1,218),(1,472)),(218,(1,433),(1,236)),(223,(1,1581),(1,8)),(231,(1,1000),(1,50)),(252,(1,764),(1,95)),(253,(1,1460),(1,15))] [(0,1,101),(37,1,823),(73,1,337),(101,1,109),(110,0,977),(112,1,2521),(127,0,449),(132,1,1409),(144,1,2339),(159,0,167),(160,1,233),(162,1,251),(169,1,269),(189,0,4129),(193,1,467),(212,1,821),(213,1,131)]
private def ps_41 : List ℕ := [3,5,7,11,13,17,19,23,557]
private def ent_41 : Bool := checkEntryFast primeTree 6 2533 41 ps_41 (1,2352) [(0,(1,0),(1,2352)),(21,(1,407),(1,555)),(31,(1,1443),(1,65)),(34,(0,0),(1,1696)),(41,(1,375),(1,593)),(72,(1,21),(1,1819)),(112,(1,61),(1,1467)),(122,(1,538),(1,421)),(128,(1,2),(1,2215)),(131,(1,331),(1,674)),(191,(1,2065),(1,5)),(211,(1,989),(1,178)),(212,(1,160),(1,1031)),(230,(1,428),(1,532)),(235,(1,1509),(1,52)),(239,(1,1996),(1,10)),(245,(1,1437),(1,67)),(255,(1,2270),(1,1))] [(2,1,15581),(12,1,139),(18,1,233),(32,1,269),(36,1,21937),(45,0,769),(46,0,353),(58,1,103),(61,0,2153),(69,0,229),(125,0,397),(138,1,677),(141,0,1259),(144,1,193),(160,1,113),(162,1,1237),(172,1,269),(175,0,379),(188,1,163),(215,0,101)]
private def ps_42 : List ℕ := [3,5,7,11,13,17,19,23,139]
private def ent_42 : Bool := checkEntryFast primeTree 6 2533 42 ps_42 (0,103) [(2,(1,6),(1,1863)),(32,(1,3),(1,1978)),(34,(0,0),(1,1465)),(43,(1,594),(1,247)),(47,(1,1128),(1,72)),(58,(1,317),(1,495)),(63,(1,1611),(1,19)),(71,(1,547),(1,279)),(97,(1,180),(1,744)),(116,(1,221),(1,644)),(122,(1,538),(1,284)),(123,(1,1444),(1,34)),(128,(1,2),(1,2070)),(155,(1,900),(1,118)),(189,(1,1336),(1,44)),(208,(1,43),(1,1346)),(231,(1,1270),(1,50)),(247,(1,1739),(1,12)),(252,(1,764),(1,172)),(253,(1,1685),(1,15))] [(0,1,103),(12,1,2309),(18,1,3607),(19,0,101),(24,1,127),(36,1,271),(72,1,2129),(73,1,337),(92,1,109),(100,1,281),(117,0,197),(160,1,179),(162,1,167),(172,1,241),(179,0,839),(202,0,101),(207,0,107),(213,1,131),(248,0,379)]
private def ps_43 : List ℕ := [3,5,7,11,13,17,19,23,53]
private def ent_43 : Bool := checkEntryFast primeTree 6 2533 43 ps_43 (1,2148) [(0,(1,0),(1,2148)),(12,(1,37),(1,1220)),(18,(1,35),(1,1238)),(21,(1,193),(1,555)),(24,(1,29),(1,1300)),(27,(1,490),(1,232)),(39,(1,480),(1,237)),(55,(1,891),(1,84)),(57,(1,397),(1,303)),(72,(1,21),(1,1424)),(100,(1,75),(1,923)),(122,(1,538),(1,205)),(125,(1,1203),(1,39)),(135,(1,390),(1,310)),(137,(1,123),(1,732)),(175,(1,1254),(1,33)),(188,(1,471),(1,244)),(211,(1,577),(1,178)),(217,(1,543),(1,198)),(218,(1,433),(1,268)),(235,(1,1062),(1,52))] [(1,1,317),(31,0,2551),(32,1,677),(34,1,163),(46,1,257),(65,1,239),(91,0,1091),(109,0,1187),(112,1,277),(128,1,107),(138,1,317),(141,0,193),(168,1,101),(202,0,101),(208,1,149),(239,0,179),(245,0,181),(248,0,379),(255,0,4099)]
private def ps_44 : List ℕ := [3,5,7,11,13,17,19,23,97]
private def ent_44 : Bool := checkEntryFast primeTree 6 2533 44 ps_44 (0,313) [(2,(1,6),(1,1804)),(9,(1,79),(1,1014)),(18,(1,35),(1,1357)),(32,(1,3),(1,1928)),(34,(0,0),(1,1392)),(36,(1,26),(1,1430)),(58,(1,317),(1,449)),(71,(1,502),(1,279)),(97,(1,153),(1,744)),(100,(1,75),(1,1043)),(116,(1,221),(1,582)),(122,(1,538),(1,255)),(127,(1,1877),(1,4)),(128,(1,2),(1,2032)),(143,(1,904),(1,101)),(144,(1,14),(1,1630)),(188,(1,471),(1,304)),(189,(1,1260),(1,44)),(206,(1,481),(1,287)),(208,(1,43),(1,1276)),(212,(1,160),(1,723)),(231,(1,1195),(1,50))] [(0,1,313),(3,1,347),(13,0,223),(24,1,101),(46,0,353),(53,1,157),(72,1,233),(73,1,337),(76,1,131),(93,0,1931),(110,0,977),(112,1,433),(117,0,149),(138,1,109),(145,1,1031),(179,0,367),(193,1,467),(207,0,103)]
private def ps_45 : List ℕ := [3,5,7,11,13,17,19,23,34147]
private def ent_45 : Bool := checkEntryFast primeTree 6 2533 45 ps_45 (1,2505) [(0,(1,0),(1,2505)),(24,(1,29),(1,2245)),(34,(0,0),(1,2232)),(58,(1,317),(1,1477)),(71,(1,1548),(1,279)),(72,(1,21),(1,2314)),(83,(1,1485),(1,312)),(93,(1,1932),(1,116)),(97,(1,851),(1,744)),(107,(1,1934),(1,112)),(112,(1,61),(1,2098)),(122,(1,538),(1,1102)),(144,(1,14),(1,2348)),(159,(1,2242),(1,30)),(162,(1,68),(1,2066)),(167,(1,1898),(1,124)),(179,(1,1834),(1,146)),(206,(1,481),(1,1181)),(218,(1,433),(1,1251)),(230,(1,428),(1,1261)),(247,(1,2362),(1,12)),(252,(1,764),(1,828))] [(3,1,347),(12,1,177127),(13,1,139),(36,1,181),(37,1,823),(46,0,353),(47,0,50773),(53,1,157),(63,0,6263),(100,1,149),(101,1,109),(110,0,977),(116,1,1237),(126,0,2689),(127,0,739),(128,1,2801),(132,1,539401),(138,1,233),(155,0,8627),(160,1,173),(169,1,269),(188,1,929),(193,1,467),(212,1,23293),(213,1,131),(223,0,101),(231,0,18691)]
private def ps_46 : List ℕ := [3,5,7,11,13,17,19,23,29,137]
private def ent_46 : Bool := checkEntryFast primeTree 6 2533 46 ps_46 (0,0) [(10,(1,46),(1,1895)),(24,(1,37),(1,1973)),(41,(1,270),(1,1154)),(72,(1,26),(1,2027)),(81,(1,245),(1,1206)),(82,(1,132),(1,1505)),(102,(1,366),(1,943)),(116,(1,317),(1,1061)),(144,(1,21),(1,2094)),(244,(1,538),(1,700)),(247,(1,1993),(1,34)),(261,(1,209),(1,1310)),(306,(1,266),(1,1167)),(319,(1,2017),(1,30)),(320,(0,0),(1,2174)),(322,(1,78),(1,1723)),(335,(1,1530),(1,124)),(384,(1,9),(1,2217)),(416,(1,43),(1,1926)),(447,(1,2223),(1,8)),(495,(1,2187),(1,12)),(501,(1,1715),(1,80)),(510,(1,1943),(1,40))] [(7,0,179),(29,0,521),(42,1,103),(47,1,173),(48,1,853),(67,1,3793),(68,1,24329),(69,0,181),(78,1,113),(87,0,2551),(107,1,157),(121,0,349),(149,1,883),(162,1,7621),(200,1,9907),(203,1,109),(209,1,227),(215,0,6733),(224,1,8699),(229,1,151),(238,1,107),(242,0,811),(252,0,2689),(256,1,2297),(269,1,151),(273,1,433),(276,1,1039),(354,0,113),(376,1,317),(387,1,467),(421,1,113),(424,1,173),(427,1,131),(433,1,107),(436,1,709),(442,0,103),(449,1,1607),(458,1,347),(460,1,1811),(463,0,127),(469,0,3449),(481,1,389),(490,0,1213),(496,0,379),(507,0,373)]
private def ps_47 : List ℕ := [3,5,7,11,13,17,19,23,179]
private def ent_47 : Bool := checkEntryFast primeTree 6 2533 47 ps_47 (1,2266) [(0,(1,0),(1,2266)),(12,(1,37),(1,1466)),(21,(1,296),(1,555)),(31,(1,1205),(1,65)),(36,(1,26),(1,1531)),(41,(1,269),(1,593)),(61,(1,1075),(1,91)),(72,(1,21),(1,1633)),(92,(1,257),(1,614)),(109,(1,937),(1,121)),(112,(1,61),(1,1242)),(122,(1,538),(1,309)),(135,(1,537),(1,310)),(137,(1,207),(1,732)),(144,(1,14),(1,1741)),(157,(1,910),(1,130)),(162,(1,68),(1,1189)),(168,(1,59),(1,1250)),(211,(1,785),(1,178)),(218,(1,433),(1,385)),(239,(1,1817),(1,10)),(255,(1,2156),(1,1))] [(1,1,317),(2,1,701),(5,1,3209),(18,1,2099),(24,1,149),(34,1,10007),(95,0,8521),(100,1,521),(105,1,131),(128,1,173),(138,1,107),(160,1,137),(175,0,7187),(192,1,733),(201,0,293),(202,0,101),(206,1,383),(208,1,233),(235,0,1307),(245,0,439)]
private def ps_48 : List ℕ := [3,5,7,11,13,17,19,23,29,157]
private def ent_48 : Bool := checkEntryFast primeTree 6 2533 48 ps_48 (0,0) [(2,(1,7),(1,2248)),(13,(1,336),(1,1044)),(42,(1,149),(1,1484)),(43,(1,698),(1,555)),(64,(1,3),(1,2335)),(83,(1,651),(1,593)),(102,(1,366),(1,970)),(115,(1,1125),(1,303)),(141,(1,560),(1,689)),(152,(1,89),(1,1684)),(193,(1,189),(1,1384)),(201,(1,470),(1,812)),(213,(1,945),(1,379)),(221,(1,1520),(1,135)),(257,(1,55),(1,1856)),(315,(1,1532),(1,130)),(322,(1,78),(1,1745)),(330,(1,259),(1,1199)),(333,(1,911),(1,406)),(365,(1,1419),(1,175)),(416,(1,43),(1,1947)),(422,(1,505),(1,771)),(473,(1,1236),(1,249)),(505,(1,1700),(1,86))] ([(4,1,139901),(24,1,239),(36,1,1619),(37,1,2671),(63,0,12241),(68,1,5657),(78,1,127),(82,1,6791),(91,0,199),(92,0,353),(111,0,151),(117,1,251),(125,0,131),(131,1,239),(144,1,661),(173,0,113),(177,0,199),(183,0,281),(185,1,103),(190,1,197),(220,0,977),(224,1,907),(238,0,263),(244,1,359),(256,1,389),(264,1,103),(276,1,181),(283,0,131),(289,1,2203),(306,1,107),(309,1,277),(325,1,1033),(345,0,229),(351,0,2383),(354,0,113),(369,0,419),(383,0,55763),(402,1,739),(403,1,211),(404,0,101),(410,0,601),(413,1,149),(424,1,6961),(436,1,947),(453,1,109),(460,1,223),(471,0,607),(479,0,66841),(482,0,107),(490,0,1213)] ++ [(491,0,16223),(496,0,379),(497,0,251),(511,0,1361)])
private def ps_49 : List ℕ := [3,5,7,11,13,17,19,23,1223]
private def ent_49 : Bool := checkEntryFast primeTree 6 2533 49 ps_49 (1,2398) [(0,(1,0),(1,2398)),(12,(1,37),(1,1790)),(17,(1,210),(1,1083)),(18,(1,35),(1,1799)),(32,(1,3),(1,2213)),(34,(0,0),(1,1824)),(39,(1,992),(1,237)),(41,(1,469),(1,593)),(45,(1,929),(1,263)),(109,(1,1322),(1,121)),(122,(1,538),(1,526)),(128,(1,2),(1,2298)),(131,(1,411),(1,674)),(138,(1,85),(1,1480)),(141,(1,794),(1,337)),(160,(0,0),(1,2047)),(168,(1,59),(1,1609)),(175,(1,1814),(1,33)),(217,(1,1097),(1,198)),(218,(1,433),(1,636)),(230,(1,428),(1,643)),(239,(1,2086),(1,10)),(255,(1,2334),(1,1))] [(1,1,317),(2,1,1277),(24,1,503),(27,0,239),(36,1,271),(46,0,353),(65,1,239),(69,1,601),(76,1,307),(91,0,7639),(92,1,107),(100,1,2617),(125,0,769),(126,0,2689),(188,1,821),(208,1,1999),(211,0,229),(215,0,137),(235,0,349),(245,0,3371)]
private def ps_50 : List ℕ := [3,5,7,11,13,17,19,23,491]
private def ent_50 : Bool := checkEntryFast primeTree 6 2533 50 ps_50 (0,0) [(18,(1,35),(1,1646)),(27,(1,840),(1,232)),(36,(1,26),(1,1705)),(45,(1,776),(1,263)),(57,(1,715),(1,303)),(58,(1,317),(1,676)),(76,(1,89),(1,1284)),(92,(1,257),(1,784)),(95,(1,1751),(1,23)),(100,(1,75),(1,1365)),(112,(1,61),(1,1446)),(116,(1,221),(1,869)),(125,(1,1624),(1,39)),(137,(1,288),(1,732)),(144,(1,14),(1,1902)),(172,(1,218),(1,877)),(188,(1,471),(1,474)),(192,(1,9),(1,1994)),(206,(1,481),(1,457)),(211,(1,962),(1,178)),(215,(1,1534),(1,47)),(230,(1,428),(1,519)),(239,(1,1976),(1,10)),(245,(1,1407),(1,67)),(252,(1,764),(1,271))] [(1,1,317),(24,1,353),(32,1,1543),(35,1,593),(55,0,269),(69,0,131),(105,1,131),(109,0,2027),(110,0,977),(126,0,2689),(162,1,431),(168,1,6701),(175,0,2671),(212,1,2729),(235,0,7489)]
private def ps_51 : List ℕ := [3,5,7,11,13,17,19,23,29,71]
private def ent_51 : Bool := checkEntryFast primeTree 6 2533 51 ps_51 (1,2424) [(0,(1,0),(1,2424)),(9,(1,70),(1,1637)),(22,(1,183),(1,1243)),(68,(0,0),(1,1917)),(78,(1,410),(1,768)),(82,(1,132),(1,1386)),(102,(1,366),(1,831)),(116,(1,317),(1,926)),(127,(1,2034),(1,19)),(190,(1,1237),(1,186)),(195,(1,420),(1,744)),(232,(1,221),(1,1139)),(244,(1,538),(1,590)),(247,(1,1896),(1,34)),(249,(1,1264),(1,174)),(288,(1,14),(1,2088)),(294,(1,293),(1,969)),(319,(1,1930),(1,30)),(324,(1,68),(1,1645)),(330,(1,259),(1,1045)),(335,(1,1423),(1,124)),(373,(1,1240),(1,184)),(389,(1,321),(1,921)),(463,(1,1762),(1,50)),(469,(1,1120),(1,231))] ([(2,1,293),(10,1,167),(24,1,227),(33,1,7333),(36,1,131),(39,1,263),(72,1,151),(75,1,823),(92,0,353),(95,0,389),(107,1,157),(113,0,109),(144,1,18329),(147,0,461),(152,1,3137),(162,1,113),(200,1,5077),(205,0,349),(209,0,269),(215,0,131),(224,1,1481),(229,1,151),(252,1,223),(256,1,114001),(267,0,193),(273,1,433),(274,1,4759),(276,1,109),(291,1,1031),(301,1,239),(311,0,1601),(320,1,6529),(336,1,977),(344,1,271),(350,0,181),(354,0,113),(359,0,2221),(384,1,13337),(385,1,5483),(422,1,449),(434,1,109),(436,1,167),(447,0,7673),(450,0,137),(470,1,139),(490,0,1213),(495,0,487),(496,0,379),(501,0,373),(504,1,149)] ++ [(507,0,8287)])
private def ps_52 : List ℕ := [3,5,7,11,13,17,19,23,29,41]
private def ent_52 : Bool := checkEntryFast primeTree 6 2533 52 ps_52 (0,0) [(2,(1,7),(1,2120)),(9,(1,54),(1,1637)),(19,(1,225),(1,1014)),(21,(1,211),(1,1076)),(22,(1,183),(1,1133)),(29,(1,506),(1,551)),(30,(1,462),(1,598)),(69,(1,176),(1,1150)),(82,(1,132),(1,1286)),(87,(1,961),(1,247)),(113,(1,373),(1,735)),(116,(1,317),(1,829)),(144,(1,21),(1,1946)),(162,(1,97),(1,1426)),(247,(1,1802),(1,34)),(249,(1,1156),(1,174)),(255,(1,2189),(1,4)),(261,(1,125),(1,1310)),(288,(1,14),(1,2024)),(324,(1,68),(1,1550)),(373,(1,1129),(1,184)),(379,(1,1721),(1,44)),(402,(1,216),(1,1052)),(412,(1,481),(1,568)),(469,(1,997),(1,231)),(470,(1,931),(1,260))] [(1,1,331),(10,1,227),(24,1,229),(39,1,263),(42,1,5039),(48,1,673),(64,1,136601),(68,1,653),(72,1,1777),(92,0,353),(101,0,283),(107,1,157),(121,0,983),(127,0,48247),(152,1,431),(209,1,227),(215,0,1997),(220,0,977),(229,1,151),(232,1,347),(235,0,1787),(244,1,457),(252,0,2689),(269,0,139),(273,1,433),(274,1,163),(276,1,131),(291,1,1031),(330,1,569),(336,1,307),(344,1,379),(359,0,653),(382,0,1093),(387,1,467),(415,0,7159),(421,1,113),(422,1,443),(430,1,179),(434,1,433),(442,1,109),(449,0,131),(458,1,677),(481,1,389),(496,0,379)]
private def ps_53 : List ℕ := [3,5,7,11,13,17,19,23,29,1259]
private def ent_53 : Bool := checkEntryFast primeTree 6 2533 53 ps_53 (1,2507) [(0,(1,0),(1,2507)),(9,(1,240),(1,1637)),(21,(1,563),(1,1076)),(30,(1,462),(1,1226)),(42,(1,149),(1,1836)),(48,(1,29),(1,2258)),(72,(1,26),(1,2262)),(81,(1,473),(1,1206)),(82,(1,132),(1,1886)),(102,(1,366),(1,1391)),(143,(1,1562),(1,279)),(152,(1,89),(1,2012)),(167,(1,1501),(1,312)),(205,(1,1387),(1,367)),(232,(1,221),(1,1675)),(274,(1,93),(1,2001)),(306,(1,266),(1,1586)),(311,(1,1921),(1,118)),(342,(1,601),(1,1013)),(379,(1,2179),(1,44)),(412,(1,481),(1,1188)),(422,(1,505),(1,1160)),(434,(1,468),(1,1217)),(447,(1,2391),(1,8)),(458,(1,459),(1,1230)),(470,(1,931),(1,665))] [(7,0,1097),(24,1,1237),(27,1,139),(29,0,719),(36,1,151),(41,0,223),(87,0,1223),(95,0,107),(116,1,677),(121,0,181),(129,1,1223),(149,1,883),(162,1,9679),(203,1,109),(235,0,193),(242,0,811),(247,0,59557),(255,0,101),(264,1,1013),(273,1,433),(288,1,1409),(291,1,1031),(301,1,239),(322,1,103),(324,1,857),(344,1,2713),(354,0,113),(359,0,397),(373,0,283),(376,1,241),(382,0,1093),(387,0,191),(390,1,463),(404,0,101),(421,1,113),(424,1,109),(427,1,131),(433,1,107),(442,0,103),(449,1,1607),(450,0,137),(460,1,523),(481,1,389),(504,1,971)]
private def ps_54 : List ℕ := [3,5,7,11,13,17,19,23,29,83]
private def ent_54 : Bool := checkEntryFast primeTree 6 2533 54 ps_54 (0,0) [(2,(1,7),(1,2194)),(19,(1,286),(1,1014)),(22,(1,183),(1,1274)),(42,(1,149),(1,1366)),(53,(1,546),(1,603)),(69,(1,228),(1,1150)),(72,(1,26),(1,1964)),(113,(1,454),(1,735)),(116,(1,317),(1,948)),(143,(1,1037),(1,279)),(184,(1,257),(1,1090)),(195,(1,440),(1,744)),(200,(1,75),(1,1647)),(232,(1,221),(1,1172)),(244,(1,538),(1,619)),(249,(1,1301),(1,174)),(264,(1,18),(1,2060)),(288,(1,14),(1,2110)),(306,(1,266),(1,1078)),(311,(1,1462),(1,118)),(342,(1,601),(1,549)),(379,(1,1832),(1,44)),(389,(1,334),(1,921)),(415,(1,1849),(1,42)),(447,(1,2175),(1,8)),(470,(1,931),(1,329)),(510,(1,1943),(1,31))] [(1,1,331),(4,1,379),(7,0,263),(10,1,27427),(30,1,1087),(36,1,613),(41,0,131),(64,1,1409),(68,1,233),(95,0,373),(102,1,1609),(107,1,157),(127,0,1187),(129,1,1223),(137,1,859),(147,1,337),(150,1,2081),(203,1,109),(215,0,953),(229,1,151),(235,0,311),(238,0,263),(252,0,2689),(255,0,349),(256,1,101),(273,0,103),(276,1,5839),(287,0,1933),(294,1,137),(301,1,239),(322,1,757),(344,1,3637),(350,0,181),(359,0,709),(373,0,137),(387,1,467),(412,1,107),(434,1,1181),(463,0,1553),(482,0,107),(495,0,26953),(507,0,179)]
private def ps_55 : List ℕ := [3,5,7,11,13,17,19,23,11927]
private def ent_55 : Bool := checkEntryFast primeTree 6 2533 55 ps_55 (1,2485) [(0,(1,0),(1,2485)),(12,(1,37),(1,2109)),(21,(1,873),(1,555)),(24,(1,29),(1,2149)),(31,(1,1954),(1,65)),(34,(0,0),(1,2132)),(41,(1,814),(1,593)),(61,(1,1828),(1,91)),(72,(1,21),(1,2202)),(76,(1,89),(1,1841)),(100,(1,75),(1,1918)),(122,(1,538),(1,893)),(125,(1,2102),(1,39)),(128,(1,2),(1,2435)),(144,(1,14),(1,2267)),(157,(1,1699),(1,130)),(160,(0,0),(1,2288)),(162,(1,68),(1,1942)),(188,(1,471),(1,986)),(191,(1,2354),(1,5)),(215,(1,2044),(1,47)),(230,(1,428),(1,1060)),(235,(1,2011),(1,52)),(252,(1,764),(1,646)),(255,(1,2456),(1,1))] [(5,1,3209),(32,1,9623),(35,1,593),(46,0,353),(65,1,239),(92,1,1381),(95,0,1481),(105,1,131),(110,0,977),(116,1,2069),(131,0,211),(138,1,6569),(175,0,379),(201,1,211),(211,0,317),(239,0,1021)]
private def ps_56 : List ℕ := [3,5,7,11,13,17,19,23,29,61]
private def ent_56 : Bool := checkEntryFast primeTree 6 2533 56 ps_56 (0,181) [(2,(1,7),(1,2158)),(4,(1,6),(1,2186)),(10,(1,46),(1,1767)),(30,(1,462),(1,662)),(36,(1,35),(1,1859)),(64,(1,3),(1,2252)),(68,(0,0),(1,1892)),(78,(1,410),(1,742)),(79,(1,1080),(1,237)),(83,(1,520),(1,593)),(123,(1,1504),(1,91)),(141,(1,441),(1,689)),(201,(1,360),(1,812)),(232,(1,221),(1,1116)),(244,(1,538),(1,565)),(271,(1,914),(1,310)),(294,(1,293),(1,942)),(317,(1,1318),(1,145)),(333,(1,749),(1,406)),(365,(1,1227),(1,175)),(416,(1,43),(1,1792)),(423,(1,1222),(1,178)),(430,(1,987),(1,272)),(434,(1,468),(1,656)),(470,(1,931),(1,301)),(479,(1,2128),(1,10)),(497,(1,966),(1,282)),(510,(1,1943),(1,24))] [(0,1,181),(3,1,317),(22,1,1049),(24,1,32467),(25,0,157),(37,1,2671),(42,1,2441),(45,0,137),(48,1,3331),(63,0,487),(72,1,6779),(92,0,353),(117,1,251),(131,1,239),(152,1,167),(162,1,373),(183,0,4391),(185,1,103),(191,0,353),(200,1,107),(211,1,131),(219,0,227),(263,0,251),(276,1,5189),(283,0,457),(325,0,157),(336,1,13103),(344,1,173),(345,0,743),(354,0,113),(385,1,5483),(393,1,1973),(403,1,211),(422,1,239),(431,0,101),(435,0,2467),(450,0,137),(453,1,109),(471,0,269),(473,0,101),(490,0,1213),(491,0,809),(505,0,3413),(511,0,523)]
private def ps_57 : List ℕ := [3,5,7,11,13,17,19,23,41]
private def ent_57 : Bool := checkEntryFast primeTree 6 2533 57 ps_57 (1,2120) [(0,(1,0),(1,2120)),(2,(1,6),(1,1657)),(12,(1,37),(1,1174)),(34,(0,0),(1,1215)),(36,(1,26),(1,1257)),(55,(1,848),(1,84)),(57,(1,373),(1,303)),(72,(1,21),(1,1368)),(91,(1,747),(1,104)),(95,(1,1305),(1,23)),(100,(1,75),(1,880)),(109,(1,681),(1,121)),(122,(1,538),(1,185)),(125,(1,1156),(1,39)),(131,(1,125),(1,674)),(137,(1,109),(1,732)),(144,(1,14),(1,1482)),(175,(1,1198),(1,33)),(188,(1,471),(1,224)),(191,(1,1677),(1,5)),(215,(1,1068),(1,47)),(230,(1,428),(1,254)),(235,(1,997),(1,52)),(239,(1,1569),(1,10)),(252,(1,764),(1,98)),(255,(1,1990),(1,1))] [(1,1,317),(5,1,3209),(18,1,1327),(24,1,131),(35,1,593),(46,1,173),(61,0,983),(105,1,131),(110,0,977),(112,1,2081),(126,0,2689),(135,0,139),(162,1,661),(168,1,127),(206,1,127),(211,0,347),(245,0,113)]
private def ps_58 : List ℕ := [3,5,7,11,13,17,19,23,29,103]
private def ent_58 : Bool := checkEntryFast primeTree 6 2533 58 ps_58 (0,3359) [(2,(1,7),(1,2205)),(13,(1,300),(1,1044)),(24,(1,37),(1,1935)),(48,(1,29),(1,1989)),(72,(1,26),(1,1997)),(79,(1,1178),(1,237)),(85,(1,552),(1,632)),(102,(1,366),(1,897)),(105,(1,496),(1,714)),(150,(1,350),(1,927)),(162,(1,97),(1,1584)),(173,(1,925),(1,354)),(184,(1,257),(1,1127)),(213,(1,878),(1,379)),(232,(1,221),(1,1208)),(251,(1,1924),(1,39)),(257,(1,45),(1,1856)),(271,(1,1012),(1,310)),(274,(1,93),(1,1598)),(283,(1,950),(1,337)),(317,(1,1425),(1,145)),(351,(1,1961),(1,33)),(365,(1,1338),(1,175)),(369,(1,724),(1,488)),(402,(1,216),(1,1232)),(435,(1,1265),(1,198)),(473,(1,1151),(1,249)),(491,(1,1730),(1,67)),(510,(1,1943),(1,36))] [(0,1,3359),(4,1,2351),(10,1,12721),(11,0,223),(30,1,149),(36,1,619),(45,0,101),(55,0,4987),(63,0,6871),(64,1,48491),(65,1,1669),(68,1,163),(71,1,593),(82,1,139),(92,0,353),(117,1,251),(139,1,601),(152,1,4861),(165,0,359),(177,1,163),(191,0,11551),(200,1,677),(220,0,977),(238,1,131),(242,0,811),(252,0,2689),(256,1,953),(264,1,233),(275,0,617),(288,1,151),(309,1,277),(322,1,383),(330,1,3739),(333,0,107),(350,0,181),(382,0,1093),(385,1,5483),(393,1,1973),(416,1,1861),(423,0,193),(430,1,163),(434,1,293),(450,0,137),(460,1,113),(479,0,71741),(482,0,107),(490,0,1213),(497,0,1447)]
private def ps_59 : List ℕ := [3,5,7,11,13,17,19,23,29,967]
private def ent_59 : Bool := checkEntryFast primeTree 6 2533 59 ps_59 (1,2498) [(0,(1,0),(1,2498)),(2,(1,7),(1,2382)),(4,(1,6),(1,2397)),(22,(1,183),(1,1722)),(25,(1,512),(1,1107)),(42,(1,149),(1,1794)),(43,(1,1025),(1,555)),(48,(1,29),(1,2228)),(63,(1,2056),(1,65)),(72,(1,26),(1,2231)),(82,(1,132),(1,1839)),(91,(1,1539),(1,263)),(144,(1,21),(1,2294)),(150,(1,350),(1,1373)),(219,(1,1869),(1,121)),(221,(1,1831),(1,135)),(224,(1,61),(1,2074)),(244,(1,538),(1,1063)),(264,(1,18),(1,2317)),(271,(1,1464),(1,310)),(275,(1,830),(1,732)),(276,(1,85),(1,1998)),(277,(1,787),(1,770)),(330,(1,259),(1,1547)),(333,(1,1267),(1,406)),(336,(1,59),(1,2078)),(351,(1,2204),(1,33)),(402,(1,216),(1,1644)),(460,(1,428),(1,1224))] [(3,1,317),(5,1,16007),(35,0,101),(37,1,2671),(79,0,227),(83,0,197),(92,0,353),(102,1,6949),(105,0,419),(111,0,547),(117,1,251),(125,0,16421),(131,0,419),(152,1,1987),(165,0,191),(173,0,101),(177,1,163),(183,0,131),(184,1,109),(185,1,103),(193,0,137),(213,0,107),(251,0,83047),(289,1,2203),(294,1,829),(309,1,277),(315,0,10889),(320,1,89269),(345,0,347),(350,0,181),(376,1,1669),(384,1,199),(390,1,2143),(393,0,277),(422,1,173),(435,0,1031),(453,1,109),(471,0,193),(473,0,5839),(479,0,2221),(482,0,107),(491,0,569),(496,0,379),(497,0,389)]
private def ps_60 : List ℕ := [3,5,7,11,13,17,19,23,29,53]
private def ent_60 : Bool := checkEntryFast primeTree 6 2533 60 ps_60 (0,5927) [(2,(1,7),(1,2148)),(19,(1,250),(1,1014)),(24,(1,37),(1,1820)),(41,(1,193),(1,1154)),(42,(1,149),(1,1280)),(53,(1,490),(1,603)),(78,(1,410),(1,719)),(95,(1,1583),(1,72)),(113,(1,397),(1,735)),(143,(1,944),(1,279)),(144,(1,21),(1,1981)),(184,(1,257),(1,991)),(187,(1,1399),(1,116)),(190,(1,1237),(1,161)),(195,(1,393),(1,744)),(200,(1,75),(1,1567)),(235,(1,1317),(1,138)),(249,(1,1203),(1,174)),(287,(1,1452),(1,101)),(306,(1,266),(1,973)),(319,(1,1883),(1,30)),(320,(0,0),(1,2073)),(324,(1,68),(1,1600)),(335,(1,1364),(1,124)),(389,(1,292),(1,921)),(430,(1,987),(1,258)),(434,(1,468),(1,635)),(436,(1,433),(1,672)),(469,(1,1062),(1,231)),(495,(1,2080),(1,12))] [(0,1,5927),(1,1,331),(4,1,773),(27,1,139),(36,1,271),(68,1,2851),(82,1,2957),(92,0,353),(102,1,331),(129,1,1223),(149,0,223),(150,1,461),(167,0,251),(224,1,107),(229,1,151),(238,0,263),(242,0,811),(256,1,58991),(269,1,151),(273,1,433),(276,1,11047),(288,1,3463),(291,1,1031),(342,1,487),(379,0,17761),(390,1,503),(410,0,601),(416,1,569),(421,1,113),(424,1,233),(433,1,107),(460,1,557),(463,0,15329),(481,1,389),(490,0,1213),(507,0,787)]
private def ps_61 : List ℕ := [3,5,7,11,13,17,19,23,29,337]
private def ent_61 : Bool := checkEntryFast primeTree 6 2533 61 ps_61 (1,2480) [(0,(1,0),(1,2480)),(10,(1,46),(1,2022)),(24,(1,37),(1,2083)),(30,(1,462),(1,960)),(43,(1,832),(1,555)),(64,(1,3),(1,2378)),(78,(1,410),(1,1057)),(83,(1,783),(1,593)),(116,(1,317),(1,1235)),(165,(1,624),(1,755)),(173,(1,1159),(1,354)),(190,(1,1237),(1,316)),(193,(1,248),(1,1384)),(213,(1,1111),(1,379)),(256,(1,2),(1,2422)),(257,(1,81),(1,1856)),(277,(1,609),(1,770)),(315,(1,1664),(1,130)),(330,(1,259),(1,1355)),(351,(1,2104),(1,33)),(383,(1,2343),(1,5)),(390,(1,238),(1,1408)),(423,(1,1545),(1,178)),(435,(1,1497),(1,198)),(460,(1,428),(1,1011)),(471,(1,1983),(1,52)),(473,(1,1383),(1,249)),(511,(1,2449),(1,1))] [(2,1,131413),(4,1,45263),(22,1,241),(36,1,227),(37,0,137),(42,1,5101),(48,1,383),(63,0,27953),(68,1,241),(71,1,593),(72,1,431),(91,0,7589),(105,0,359),(111,0,103),(115,0,271),(117,1,251),(125,0,18049),(144,1,1399),(152,1,761),(162,1,101),(183,0,23669),(184,1,5581),(185,1,103),(200,1,211),(220,0,977),(232,1,1487),(251,0,29027),(283,0,173),(289,0,193),(294,1,761),(306,1,353),(309,1,277),(320,1,1871),(333,0,131),(350,0,181),(384,1,1553),(393,0,523),(413,1,149),(422,1,2347),(424,1,251),(431,0,173),(479,0,929),(482,0,107),(491,0,179),(497,0,197)]
private def ps_62 : List ℕ := [3,5,7,11,13,17,19,23,29,73]
private def ent_62 : Bool := checkEntryFast primeTree 6 2533 62 ps_62 (0,239) [(13,(1,265),(1,1044)),(24,(1,37),(1,1878)),(36,(1,35),(1,1894)),(42,(1,149),(1,1339)),(43,(1,570),(1,555)),(64,(1,3),(1,2274)),(78,(1,410),(1,773)),(85,(1,514),(1,632)),(190,(1,1237),(1,188)),(193,(1,134),(1,1384)),(201,(1,378),(1,812)),(213,(1,811),(1,379)),(244,(1,538),(1,595)),(251,(1,1866),(1,39)),(256,(1,2),(1,2337)),(306,(1,266),(1,1038)),(315,(1,1396),(1,130)),(320,(0,0),(1,2114)),(322,(1,78),(1,1612)),(330,(1,259),(1,1056)),(345,(1,730),(1,436)),(351,(1,1909),(1,33)),(365,(1,1263),(1,175)),(376,(1,471),(1,683)),(412,(1,481),(1,660)),(436,(1,433),(1,734)),(470,(1,931),(1,313)),(471,(1,1746),(1,52)),(491,(1,1660),(1,67)),(504,(1,764),(1,414)),(510,(1,1943),(1,28))] [(0,1,239),(4,1,1301),(5,1,16007),(10,1,107),(11,1,3209),(22,1,211),(30,1,157),(65,1,1669),(72,1,167),(97,1,1289),(116,1,179),(125,0,1823),(131,0,107),(152,1,2417),(165,0,431),(173,0,1579),(185,1,103),(221,0,379),(224,1,16349),(225,0,101),(242,0,811),(283,0,1877),(289,1,2203),(294,1,193),(309,1,277),(324,1,751),(333,0,619),(342,1,229),(344,1,2677),(382,0,1093),(383,0,443),(390,1,223),(402,1,1229),(410,0,601),(416,1,613),(423,0,227),(424,1,103),(435,0,457),(453,1,109),(473,0,173),(482,0,107),(511,0,28753)]
private def ps_63 : List ℕ := [3,5,7,11,13,17,19,23,29,37]
private def ent_63 : Bool := checkEntryFast primeTree 6 2533 63 ps_63 (1,2389) [(0,(1,0),(1,2389)),(10,(1,46),(1,1676)),(42,(1,149),(1,1196)),(43,(1,486),(1,555)),(55,(1,976),(1,232)),(72,(1,26),(1,1838)),(116,(1,317),(1,804)),(125,(1,1371),(1,103)),(141,(1,386),(1,689)),(152,(1,89),(1,1436)),(165,(1,347),(1,755)),(173,(1,750),(1,354)),(190,(1,1237),(1,140)),(201,(1,314),(1,812)),(213,(1,696),(1,379)),(219,(1,1299),(1,121)),(221,(1,1248),(1,135)),(276,(1,85),(1,1463)),(277,(1,341),(1,770)),(294,(1,293),(1,861)),(306,(1,266),(1,909)),(320,(0,0),(1,2033)),(330,(1,259),(1,917)),(336,(1,59),(1,1587)),(342,(1,601),(1,446)),(416,(1,43),(1,1709)),(424,(1,160),(1,1168)),(458,(1,459),(1,580)),(471,(1,1627),(1,52)),(505,(1,1460),(1,86)),(510,(1,1943),(1,20))] [(2,1,101),(4,1,2441),(17,1,349),(30,1,239),(48,1,149),(64,1,1759),(68,1,1087),(71,1,593),(78,1,199),(82,1,103),(111,0,3001),(115,0,241),(117,1,251),(144,1,577),(162,1,1009),(177,1,163),(183,0,1847),(185,1,103),(200,1,647),(220,0,977),(238,1,113),(252,0,2689),(256,1,281),(264,1,241),(271,0,347),(317,0,167),(322,1,233),(354,0,113),(383,0,389),(385,1,5483),(390,1,103),(393,1,1973),(403,1,211),(404,0,101),(410,0,601),(435,0,3863),(436,1,179),(442,0,103),(453,0,137),(479,0,251),(482,0,107),(496,0,379),(497,0,1619)]
private def ps_64 : List ℕ := [3,5,7,11,13,17,19,23,29,227]
private def ent_64 : Bool := checkEntryFast primeTree 6 2533 64 ps_64 (0,229) [(4,(1,6),(1,2313)),(9,(1,117),(1,1637)),(19,(1,383),(1,1014)),(41,(1,318),(1,1154)),(42,(1,149),(1,1546)),(48,(1,29),(1,2076)),(72,(1,26),(1,2087)),(82,(1,132),(1,1599)),(101,(1,631),(1,677)),(102,(1,366),(1,1053)),(127,(1,2160),(1,19)),(205,(1,1049),(1,367)),(215,(1,1656),(1,112)),(224,(1,61),(1,1880)),(247,(1,2050),(1,34)),(249,(1,1493),(1,174)),(256,(1,2),(1,2401)),(267,(1,602),(1,710)),(311,(1,1631),(1,118)),(322,(1,78),(1,1800)),(336,(1,59),(1,1893)),(342,(1,601),(1,711)),(359,(1,1556),(1,146)),(376,(1,471),(1,884)),(389,(1,437),(1,921)),(390,(1,238),(1,1328)),(402,(1,216),(1,1389)),(415,(1,2005),(1,42)),(422,(1,505),(1,834)),(458,(1,459),(1,895)),(460,(1,428),(1,930)),(501,(1,1796),(1,80))] [(0,1,229),(2,1,5843),(10,1,263),(22,1,173),(33,1,7333),(47,1,173),(64,1,367),(67,0,251),(87,0,887),(116,1,257),(121,0,2243),(137,1,859),(152,1,457),(209,1,227),(220,0,977),(229,1,151),(232,1,1697),(238,0,263),(242,0,811),(244,1,181),(261,0,109),(276,1,199),(294,1,317),(301,1,239),(319,0,661),(320,1,179),(321,1,10091),(330,1,251),(335,0,151),(339,1,269),(384,1,149),(404,0,101),(416,1,38917),(421,1,113),(427,1,131),(442,0,103),(447,0,271),(449,0,103),(463,0,3733),(469,0,109),(482,0,107),(495,0,1181)]
private def ps_65 : List ℕ := [3,5,7,11,13,17,19,23,29,13873]
private def ent_65 : Bool := checkEntryFast primeTree 6 2533 65 ps_65 (1,2529) [(0,(1,0),(1,2529)),(25,(1,938),(1,1107)),(43,(1,1537),(1,555)),(68,(0,0),(1,2412)),(85,(1,1459),(1,632)),(102,(1,366),(1,1805)),(162,(1,97),(1,2243)),(173,(1,1829),(1,354)),(232,(1,221),(1,2043)),(244,(1,538),(1,1564)),(251,(1,2394),(1,39)),(256,(1,2),(1,2517)),(257,(1,338),(1,1856)),(274,(1,93),(1,2255)),(275,(1,1348),(1,732)),(276,(1,85),(1,2283)),(306,(1,266),(1,1974)),(315,(1,2180),(1,130)),(320,(0,0),(1,2473)),(322,(1,78),(1,2304)),(324,(1,68),(1,2321)),(330,(1,259),(1,1986)),(351,(1,2407),(1,33)),(376,(1,471),(1,1652)),(390,(1,238),(1,2018)),(416,(1,43),(1,2377)),(423,(1,2112),(1,178)),(460,(1,428),(1,1714)),(470,(1,931),(1,1113)),(479,(1,2482),(1,10)),(491,(1,2327),(1,67)),(505,(1,2280),(1,86))] ([(4,1,269),(5,1,16007),(11,1,3209),(17,1,349),(24,1,457),(30,1,7577),(36,1,163),(55,0,379),(63,0,283),(64,1,149),(78,1,127),(79,0,199),(83,0,1019),(92,0,353),(97,1,1289),(116,1,1229),(123,0,109),(125,0,2273),(131,1,239),(144,1,167),(152,1,739),(177,1,163),(184,1,1109),(191,0,827),(193,0,281),(201,0,421),(211,1,131),(224,1,157),(225,0,2417),(238,0,263),(263,0,1523),(288,1,63823),(309,1,277),(325,1,1033),(345,0,4931),(365,0,229),(369,0,3761),(382,1,193),(385,1,5483),(393,1,1973),(402,1,251),(412,1,199),(424,1,499),(431,0,269),(450,0,137),(453,1,109),(471,0,103),(473,0,42409),(482,0,107),(504,1,859)] ++ [(511,0,1483)])
private def ps_66 : List ℕ := [3,5,7,11,13,17,19,23,29,31,43]
private def ent_66 : Bool := checkEntryFast primeTree 6 2533 66 ps_66 (0,829) [(4,(1,7),(1,2402)),(9,(1,60),(1,2118)),(20,(1,46),(1,2173)),(44,(1,183),(1,1776)),(144,(1,26),(1,2269)),(146,(1,143),(1,1860)),(167,(1,1033),(1,593)),(204,(1,366),(1,1400)),(209,(1,391),(1,1363)),(247,(1,2009),(1,91)),(329,(1,361),(1,1416)),(380,(1,1237),(1,466)),(403,(1,792),(1,812)),(448,(1,61),(1,2116)),(503,(1,2216),(1,39)),(514,(1,22),(1,2302)),(515,(1,144),(1,1856)),(528,(1,18),(1,2333)),(541,(1,858),(1,760)),(635,(1,1855),(1,145)),(667,(1,1335),(1,406)),(691,(1,1275),(1,436)),(731,(1,1789),(1,175)),(809,(1,591),(1,1035)),(848,(1,160),(1,1813)),(863,(1,2170),(1,47)),(871,(1,1733),(1,198)),(872,(1,433),(1,1285)),(874,(1,977),(1,639)),(920,(1,428),(1,1291)),(981,(1,1570),(1,278)),(983,(1,2091),(1,67)),(1006,(1,2006),(1,92))] (([(0,1,829),(8,1,557),(10,1,631),(21,1,281),(23,1,3209),(48,1,109),(49,1,643),(60,1,2917),(69,1,167),(71,0,769),(91,0,3761),(96,1,113),(99,1,593),(114,1,5107),(128,1,53281),(129,1,199),(131,1,1669),(136,1,307),(141,0,157),(157,1,613),(159,0,14731),(166,1,179),(170,1,1783),(181,1,397),(184,0,353),(194,1,20399),(195,1,1289),(206,0,179),(232,1,109),(235,1,251),(251,0,563),(279,1,601),(304,1,233),(326,0,131),(345,1,479),(347,0,557),(353,0,233),(355,1,163),(370,1,523),(371,1,103),(383,0,421),(414,0,107),(422,0,577),(423,1,131),(438,1,181),(440,0,977),(442,0,1061),(443,0,16691),(484,0,811),(485,1,197)] ++ [(512,1,10271),(527,0,661),(548,1,157),(552,1,1367),(576,1,173),(577,1,743),(579,1,2203),(588,1,1237),(589,0,617),(590,0,1103),(606,1,457),(612,1,6151),(614,0,233),(618,1,227),(619,1,277),(630,1,383),(631,0,1031),(640,1,123821),(644,1,251),(648,1,1213),(650,0,107),(651,0,101),(660,1,419),(665,0,457),(673,0,191),(689,1,239),(700,1,389),(703,0,4337),(738,1,1697),(764,0,1093),(765,0,281),(766,0,51137),(767,0,107),(769,1,163),(780,1,821),(786,1,8969),(798,1,577),(804,1,601),(820,0,601),(824,1,181),(826,0,883),(832,1,797),(847,0,22433),(862,0,9781),(885,0,2521),(940,1,829),(941,0,307),(942,0,1049),(946,0,821),(947,0,2803)]) ++ [(959,0,311),(966,1,193),(969,1,379),(980,0,1213),(1011,0,179)])
private def ps_67 : List ℕ := [3,5,7,11,13,17,19,23,29,2293]
private def ent_67 : Bool := checkEntryFast primeTree 6 2533 67 ps_67 (1,2513) [(0,(1,0),(1,2513)),(13,(1,679),(1,1044)),(85,(1,1104),(1,632)),(102,(1,366),(1,1502)),(105,(1,1001),(1,714)),(116,(1,317),(1,1593)),(162,(1,97),(1,2058)),(193,(1,431),(1,1384)),(221,(1,1966),(1,135)),(256,(1,2),(1,2486)),(263,(1,1050),(1,674)),(271,(1,1607),(1,310)),(276,(1,85),(1,2097)),(306,(1,266),(1,1688)),(330,(1,259),(1,1695)),(333,(1,1447),(1,406)),(342,(1,601),(1,1136)),(351,(1,2297),(1,33)),(365,(1,1873),(1,175)),(383,(1,2444),(1,5)),(390,(1,238),(1,1744)),(412,(1,481),(1,1313)),(424,(1,160),(1,1908)),(430,(1,987),(1,726)),(434,(1,468),(1,1340)),(460,(1,428),(1,1395)),(471,(1,2196),(1,52)),(491,(1,2151),(1,67)),(497,(1,1653),(1,282)),(510,(1,1943),(1,147)),(511,(1,2496),(1,1))] [(24,1,911),(25,0,809),(30,1,7717),(36,1,127),(42,1,353),(43,0,401),(45,0,1063),(48,1,394963),(55,0,1597),(68,1,787),(71,1,593),(72,1,274457),(78,1,1217),(79,0,4229),(82,1,36263),(91,0,1889),(117,1,251),(123,0,1031),(131,0,251),(144,1,8513),(150,1,887),(191,0,1523),(200,1,21481),(201,0,1621),(211,1,131),(213,0,2357),(224,1,137),(225,0,1489),(242,0,811),(251,0,101),(252,0,2689),(264,1,709),(288,1,163),(309,1,277),(315,0,1693),(317,0,4657),(320,1,433),(322,1,30497),(325,1,1033),(344,1,139),(376,1,229),(382,1,193),(393,0,1283),(413,1,149),(431,0,317),(435,0,1013),(450,0,137),(453,1,109),(490,0,1213),(505,0,2879)]
private def ps_68 : List ℕ := [3,5,7,11,13,17,19,23,29,457]
private def ent_68 : Bool := checkEntryFast primeTree 6 2533 68 ps_68 (0,109) [(2,(1,7),(1,2341)),(10,(1,46),(1,2055)),(36,(1,35),(1,2124)),(42,(1,149),(1,1667)),(64,(1,3),(1,2396)),(68,(0,0),(1,2144)),(82,(1,132),(1,1718)),(91,(1,1411),(1,263)),(102,(1,366),(1,1186)),(111,(1,1900),(1,84)),(141,(1,740),(1,689)),(150,(1,350),(1,1225)),(162,(1,97),(1,1833)),(165,(1,670),(1,755)),(173,(1,1218),(1,354)),(183,(1,1807),(1,104)),(193,(1,275),(1,1384)),(219,(1,1749),(1,121)),(224,(1,61),(1,1985)),(256,(1,2),(1,2440)),(264,(1,18),(1,2236)),(294,(1,293),(1,1347)),(315,(1,1724),(1,130)),(317,(1,1681),(1,145)),(369,(1,979),(1,488)),(376,(1,471),(1,1008)),(390,(1,238),(1,1470)),(402,(1,216),(1,1513)),(423,(1,1602),(1,178)),(424,(1,160),(1,1639)),(431,(1,2053),(1,47)),(458,(1,459),(1,1026)),(491,(1,1963),(1,67)),(505,(1,1881),(1,86))] [(0,1,109),(5,1,16007),(13,0,131),(22,1,1657),(35,0,317),(48,1,31319),(71,1,593),(72,1,82469),(78,1,4153),(92,0,353),(116,1,857),(117,1,251),(125,0,811),(131,1,239),(139,1,601),(144,1,113),(152,1,277),(177,1,163),(184,1,3853),(185,1,103),(200,1,1151),(201,0,127),(213,0,1657),(220,0,977),(238,0,263),(251,0,113),(252,0,2689),(263,0,179),(276,1,241),(322,1,3167),(336,1,463),(342,1,1559),(354,0,113),(384,1,127),(385,1,5483),(403,1,211),(404,0,101),(410,0,601),(416,1,6871),(435,0,1201),(442,0,103),(473,0,191),(479,0,239),(482,0,107),(496,0,379),(497,0,2621),(511,0,11633)]
private def ps_69 : List ℕ := [3,5,7,11,13,17,19,23,29,1171]
private def ent_69 : Bool := checkEntryFast primeTree 6 2533 69 ps_69 (1,2504) [(0,(1,0),(1,2504)),(22,(1,183),(1,1754)),(24,(1,37),(1,2209)),(25,(1,534),(1,1107)),(36,(1,35),(1,2218)),(72,(1,26),(1,2253)),(82,(1,132),(1,1870)),(85,(1,959),(1,632)),(116,(1,317),(1,1475)),(165,(1,837),(1,755)),(184,(1,257),(1,1589)),(190,(1,1237),(1,448)),(191,(1,2284),(1,23)),(200,(1,75),(1,2051)),(221,(1,1861),(1,135)),(271,(1,1495),(1,310)),(277,(1,820),(1,770)),(288,(1,14),(1,2347)),(315,(1,1872),(1,130)),(320,(0,0),(1,2360)),(333,(1,1311),(1,406)),(365,(1,1769),(1,175)),(369,(1,1176),(1,488)),(430,(1,987),(1,608)),(435,(1,1707),(1,198)),(436,(1,433),(1,1249)),(458,(1,459),(1,1213)),(470,(1,931),(1,655)),(471,(1,2129),(1,52)),(479,(1,2376),(1,10)),(497,(1,1538),(1,282)),(504,(1,764),(1,827)),(505,(1,2014),(1,86)),(510,(1,1943),(1,110))] [(2,1,571),(4,1,1733),(10,1,2267),(30,1,163),(42,1,179),(43,0,1423),(64,1,1231),(65,1,1669),(68,1,109),(78,1,149),(92,0,353),(111,0,157),(115,0,10771),(123,0,18077),(131,1,239),(183,0,1039),(211,1,131),(225,0,383),(238,1,109),(242,0,811),(256,1,445183),(263,0,1193),(289,1,2203),(317,0,379),(336,1,16547),(344,1,4993),(354,0,113),(382,1,137),(383,0,15541),(384,1,109),(385,1,5483),(393,0,397),(402,1,107),(404,0,101),(416,1,479),(431,0,127),(434,1,4363),(450,0,137),(473,0,227),(490,1,487),(491,0,199)]
private def ps_70 : List ℕ := [3,5,7,11,13,17,19,23,29,31,149]
private def ent_70 : Bool := checkEntryFast primeTree 6 2533 70 ps_70 (0,2000329) [(19,(1,359),(1,1637)),(57,(1,695),(1,1162)),(62,(1,1017),(1,815)),(117,(1,1216),(1,647)),(144,(1,26),(1,2361)),(146,(1,143),(1,2039)),(189,(1,1763),(1,291)),(191,(1,2201),(1,72)),(194,(1,120),(1,2081)),(197,(1,599),(1,1282)),(204,(1,366),(1,1621)),(217,(1,1091),(1,763)),(227,(1,1126),(1,735)),(230,(1,810),(1,1021)),(243,(1,1674),(1,339)),(246,(1,1381),(1,529)),(324,(1,97),(1,2141)),(335,(1,1728),(1,312)),(471,(1,2049),(1,138)),(509,(1,2315),(0,0)),(511,(1,2479),(1,4)),(533,(1,544),(1,1360)),(573,(1,1626),(1,362)),(575,(1,2125),(1,101)),(576,(1,14),(1,2425)),(677,(1,922),(1,906)),(726,(1,1142),(1,717)),(779,(1,908),(1,921)),(895,(1,2457),(1,8)),(916,(1,459),(1,1483)),(920,(1,428),(1,1517)),(933,(1,1312),(1,571)),(953,(1,1791),(1,274)),(966,(1,939),(1,892)),(1006,(1,2006),(1,159))] ([(0,1,2000329),(3,1,331),(4,1,2953),(8,1,107),(10,1,4483),(13,0,113),(20,1,1423),(48,1,15289),(59,0,3433),(72,1,239),(74,1,197),(81,1,823),(83,0,1153),(84,1,227),(93,1,751),(96,1,191),(101,0,1187),(114,1,839),(126,1,491),(133,1,107),(151,1,823),(166,1,359),(170,1,3433),(184,0,353),(203,0,3329),(206,0,179),(241,1,103),(259,1,1223),(287,0,337),(288,1,1171),(295,1,337),(299,1,883),(300,1,223),(306,0,103),(326,0,131),(361,0,1103),(368,1,599),(375,0,101),(377,1,241),(414,1,131),(417,1,191),(419,1,227),(422,0,577),(440,0,977),(445,1,107),(448,1,859),(464,1,193),(484,0,811),(488,1,8089),(523,0,499)] ++ [(528,1,229),(539,1,151),(583,1,1031),(612,1,293),(614,0,233),(623,0,683),(634,0,131),(637,0,2657),(643,1,10091),(648,1,10597),(666,1,193),(672,1,107903),(693,0,193),(708,0,113),(717,1,193),(719,0,28979),(745,1,101),(750,0,251),(752,1,491),(759,0,93787),(780,1,16573),(808,0,101),(817,0,167),(826,0,883),(831,0,89779),(841,0,1123),(843,1,113),(844,1,347),(850,1,6833),(855,1,131),(860,1,113),(867,1,107),(868,1,683),(881,1,419),(884,1,109),(900,0,137),(918,0,193),(927,0,919),(937,0,2351),(942,1,461),(961,1,719),(963,1,389),(989,0,313),(991,0,113),(992,0,379),(997,0,271),(1003,0,47699),(1015,0,337)])
private def ps_71 : List ℕ := [3,5,7,11,13,17,19,23,29,43]
private def ent_71 : Bool := checkEntryFast primeTree 6 2533 71 ps_71 (1,2400) [(0,(1,0),(1,2400)),(25,(1,196),(1,1107)),(35,(1,212),(1,1083)),(42,(1,149),(1,1233)),(45,(1,476),(1,583)),(48,(1,29),(1,1852)),(72,(1,26),(1,1860)),(102,(1,366),(1,746)),(105,(1,391),(1,714)),(162,(1,97),(1,1434)),(165,(1,361),(1,755)),(173,(1,774),(1,354)),(191,(1,1903),(1,23)),(213,(1,729),(1,379)),(224,(1,61),(1,1603)),(244,(1,538),(1,528)),(256,(1,2),(1,2302)),(257,(1,27),(1,1856)),(271,(1,858),(1,310)),(274,(1,93),(1,1450)),(283,(1,796),(1,337)),(322,(1,78),(1,1515)),(345,(1,634),(1,436)),(390,(1,238),(1,995)),(412,(1,481),(1,574)),(430,(1,987),(1,241)),(431,(1,1698),(1,47)),(434,(1,468),(1,600)),(435,(1,1100),(1,198)),(436,(1,433),(1,639)),(470,(1,931),(1,264)),(473,(1,972),(1,249)),(491,(1,1570),(1,67)),(511,(1,2336),(1,1))] [(2,1,113),(4,1,631),(5,1,16007),(11,1,3209),(22,1,199),(63,0,12671),(65,1,1669),(71,0,157),(79,0,1609),(82,1,179),(83,0,331),(91,0,643),(92,0,353),(144,1,11689),(177,0,233),(184,1,523),(185,1,103),(220,0,977),(264,1,127),(276,1,1217),(288,1,1399),(289,1,2203),(294,1,373),(306,1,151),(315,0,101),(317,0,127),(320,1,1291),(324,1,389),(325,1,1033),(333,0,457),(382,0,1093),(383,0,281),(385,1,5483),(393,1,1973),(450,0,137),(453,1,109),(471,0,307),(479,0,157),(482,0,107),(490,1,281),(505,0,569)]
private def ps_72 : List ℕ := [3,5,7,11,13,17,19,23,29,31,197]
private def ent_72 : Bool := checkEntryFast primeTree 6 2533 72 ps_72 (0,13693) [(10,(1,51),(1,2301)),(17,(1,114),(1,2133)),(48,(1,37),(1,2350)),(57,(1,748),(1,1162)),(62,(1,1017),(1,874)),(72,(1,35),(1,2359)),(83,(1,752),(1,1154)),(114,(1,400),(1,1616)),(161,(1,280),(1,1823)),(163,(1,702),(1,1206)),(232,(1,317),(1,1764)),(243,(1,1729),(1,339)),(302,(1,839),(1,1064)),(335,(1,1773),(1,312)),(411,(1,1665),(1,367)),(453,(1,985),(1,894)),(466,(1,592),(1,1342)),(512,(1,2),(1,2506)),(528,(1,18),(1,2420)),(535,(1,1201),(1,710)),(609,(1,464),(1,1523)),(677,(1,971),(1,906)),(752,(1,471),(1,1512)),(779,(1,953),(1,921)),(804,(1,216),(1,1951)),(841,(1,800),(1,1099)),(872,(1,433),(1,1560)),(890,(1,1549),(1,444)),(895,(1,2465),(1,8)),(906,(1,493),(1,1487)),(927,(1,2309),(1,50)),(939,(1,1920),(1,231)),(953,(1,1835),(1,274)),(966,(1,939),(1,932)),(986,(1,1476),(1,500)),(1020,(1,1943),(1,220))] ([(0,1,13693),(13,0,109),(20,1,61057),(22,0,127),(39,0,839),(44,1,457),(59,0,211),(60,1,12703),(74,1,937),(81,0,307),(93,1,751),(96,1,1601),(126,1,107),(128,1,1125763),(133,1,107),(144,1,139),(146,1,101),(156,1,2099),(166,1,383),(194,1,5923),(206,0,179),(259,0,193),(275,0,419),(304,1,24407),(306,0,103),(309,1,331),(326,0,131),(333,0,4253),(366,0,103),(370,1,4937),(375,0,167),(391,0,3637),(407,1,109),(414,1,223),(419,1,227),(429,0,109),(431,0,149),(438,0,233),(440,0,977),(448,1,8969),(464,1,157),(484,0,811),(488,1,331),(495,0,269),(499,0,12491),(514,1,1193),(533,0,571),(537,1,223),(552,1,991),(588,1,281)] ++ [(603,1,239),(606,0,2671),(612,1,13513),(614,0,233),(623,0,229),(630,0,467),(634,0,131),(637,0,6991),(639,0,2819),(644,1,8527),(662,1,1667),(672,1,10631),(679,1,269),(700,1,1543),(702,0,13159),(708,0,113),(717,1,193),(747,0,2143),(750,0,251),(757,0,653),(768,1,1301),(773,1,229),(777,1,101),(798,1,241),(808,0,101),(820,0,601),(822,1,193),(832,1,167),(843,1,113),(844,1,179),(846,0,223),(850,1,6971),(867,1,107),(874,1,173),(881,1,419),(884,0,103),(899,0,1031),(916,1,251),(937,0,149),(946,0,821),(964,0,107),(980,0,1213),(989,0,131),(991,0,421),(992,0,379),(997,0,223),(1003,0,1181),(1015,0,10949)])
private def ps_73 : List ℕ := [3,5,7,11,13,17,19,23,29,31,821]
private def ent_73 : Bool := checkEntryFast primeTree 6 2533 73 ps_73 (1,2531) [(0,(1,0),(1,2531)),(10,(1,51),(1,2387)),(19,(1,562),(1,1637)),(37,(1,542),(1,1662)),(43,(1,1106),(1,1076)),(48,(1,37),(1,2431)),(62,(1,1017),(1,1146)),(128,(1,3),(1,2514)),(130,(1,38),(1,2428)),(156,(1,410),(1,1843)),(194,(1,120),(1,2259)),(217,(1,1429),(1,763)),(243,(1,1958),(1,339)),(288,(1,21),(1,2468)),(300,(1,350),(1,1938)),(302,(1,839),(1,1341)),(304,(1,89),(1,2322)),(411,(1,1906),(1,367)),(431,(1,2278),(1,112)),(471,(1,2227),(1,138)),(488,(1,538),(1,1670)),(497,(1,1711),(1,510)),(521,(1,364),(1,1911)),(648,(1,68),(1,2356)),(666,(1,630),(1,1559)),(690,(1,576),(1,1614)),(726,(1,1142),(1,1019)),(757,(1,2139),(1,202)),(834,(1,197),(1,2143)),(844,(1,505),(1,1716)),(860,(1,987),(1,1177)),(868,(1,468),(1,1770)),(906,(1,493),(1,1735)),(937,(1,1580),(1,611)),(994,(1,852),(1,1327)),(1003,(1,2339),(1,80))] ([(3,0,109),(4,1,457),(8,1,1039),(20,1,113),(22,0,127),(29,1,421),(44,1,751),(74,1,401),(96,1,2389),(107,0,103),(114,1,14221),(117,0,101),(136,1,22859),(137,1,7393),(139,0,101),(144,1,3797),(151,1,823),(166,1,127),(170,1,1487),(175,0,307),(184,0,353),(191,0,547),(215,1,157),(230,1,311),(255,0,19687),(275,0,967),(287,0,211),(293,0,1483),(295,1,337),(309,1,331),(324,1,317),(357,1,269),(377,1,241),(414,0,107),(417,1,191),(422,0,577),(429,0,1549),(440,0,977),(442,1,569),(453,0,103),(459,1,151),(466,1,313),(484,0,811),(495,0,242479),(499,0,157),(504,0,2689),(509,0,149),(511,0,151337),(512,1,809),(514,1,151)] ++ [(533,0,197),(547,1,433),(548,1,421),(573,0,5281),(575,0,1567),(581,0,283),(583,1,1031),(588,1,593),(609,0,227),(618,1,631),(630,0,467),(634,1,113),(660,1,617),(677,0,353),(700,1,139),(705,1,619),(708,0,113),(730,0,137),(745,1,101),(766,0,51137),(773,0,263),(798,0,367),(806,1,251),(808,0,101),(817,0,331),(824,1,811),(826,0,883),(831,0,1321),(832,1,43313),(843,1,113),(855,1,131),(862,1,107),(881,1,419),(899,1,1607),(916,1,137),(933,0,727),(939,0,1481),(940,1,113),(946,0,821),(953,0,31873),(961,0,577),(963,1,389),(986,1,193),(991,0,314989),(992,0,379),(997,0,1871),(1008,1,263)])
private def ps_74 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37]
private def ent_74 : Bool := checkEntryFast primeTree 6 2533 74 ps_74 (0,181) [(8,(1,6),(1,2406)),(33,(1,48),(1,2145)),(72,(1,35),(1,2214)),(85,(1,486),(1,1170)),(109,(1,976),(1,615)),(111,(1,1635),(1,232)),(113,(1,419),(1,1277)),(146,(1,143),(1,1838)),(156,(1,410),(1,1298)),(164,(1,132),(1,1865)),(170,(1,403),(1,1306)),(211,(1,879),(1,714)),(249,(1,1371),(1,363)),(283,(1,899),(1,689)),(300,(1,350),(1,1409)),(329,(1,347),(1,1416)),(347,(1,1403),(1,354)),(437,(1,1299),(1,408)),(443,(1,1858),(1,135)),(448,(1,61),(1,2093)),(503,(1,2200),(1,39)),(515,(1,137),(1,1856)),(567,(1,1442),(1,337)),(644,(1,78),(1,2041)),(660,(1,259),(1,1579)),(662,(1,667),(1,917)),(691,(1,1245),(1,436)),(731,(1,1768),(1,175)),(809,(1,566),(1,1035)),(834,(1,197),(1,1709)),(850,(1,489),(1,1168)),(885,(1,1622),(1,239)),(906,(1,493),(1,1163)),(941,(1,1627),(1,234)),(947,(1,1606),(1,249)),(1006,(1,2006),(1,87)),(1020,(1,1943),(1,107))] ([(0,1,181),(4,1,263),(10,1,2441),(20,1,16097),(22,0,127),(27,0,503),(44,1,1489),(45,1,127),(51,0,599),(60,1,479),(62,1,239),(71,0,601),(75,1,2671),(84,1,163),(87,0,419),(96,1,1327),(126,1,127),(127,0,109),(128,1,131),(130,1,1759),(136,1,1237),(141,1,113),(143,1,593),(145,1,269),(159,0,617),(166,1,103),(184,0,353),(194,1,197),(195,1,1289),(204,1,607),(223,0,149),(263,0,457),(279,1,601),(281,1,4591),(288,1,223),(289,1,4657),(304,1,359),(306,0,103),(326,0,131),(331,0,439),(345,1,479),(353,1,157),(355,0,1483),(365,0,1847),(366,1,139),(367,0,2293),(368,1,907),(371,1,103),(400,1,1307),(422,0,577)] ++ [(440,0,977),(442,0,1061),(476,0,263),(504,0,2689),(512,1,571),(514,1,281),(527,0,137),(528,1,750661),(541,0,347),(579,1,2203),(590,0,1103),(614,0,233),(619,1,277),(630,1,109),(631,0,239),(634,1,337),(651,1,1033),(673,1,131),(708,0,113),(730,1,809),(739,0,1987),(750,0,251),(765,0,389),(767,0,406661),(769,1,163),(780,1,197),(797,1,139),(805,1,307),(807,1,211),(808,0,101),(822,1,251),(832,1,60631),(844,1,107),(863,0,9127),(871,0,131),(874,1,179),(918,0,193),(920,1,137),(943,0,75503),(946,0,821),(958,0,457),(964,0,107),(966,1,269),(969,1,379),(983,0,113),(992,0,379),(994,1,557),(1011,0,1301),(1022,0,20219)])
private def ps_75 : List ℕ := [3,5,7,11,13,17,19,23,29,31,139]
private def ent_75 : Bool := checkEntryFast primeTree 6 2533 75 ps_75 (1,2522) [(0,(1,0),(1,2522)),(20,(1,46),(1,2290)),(60,(1,462),(1,1472)),(62,(1,1017),(1,802)),(91,(1,1287),(1,583)),(111,(1,1854),(1,232)),(126,(1,1514),(1,424)),(128,(1,3),(1,2484)),(146,(1,143),(1,2031)),(156,(1,410),(1,1540)),(169,(1,594),(1,1269)),(171,(1,1223),(1,632)),(211,(1,1134),(1,714)),(230,(1,810),(1,1007)),(231,(1,1738),(1,303)),(249,(1,1611),(1,363)),(324,(1,97),(1,2134)),(383,(1,2368),(1,23)),(387,(1,521),(1,1384)),(427,(1,1590),(1,379)),(437,(1,1543),(1,408)),(449,(1,409),(1,1542)),(488,(1,538),(1,1352)),(549,(1,523),(1,1376)),(555,(1,1079),(1,770)),(617,(1,900),(1,916)),(618,(1,640),(1,1210)),(644,(1,78),(1,2188)),(731,(1,1970),(1,175)),(752,(1,471),(1,1461)),(824,(1,481),(1,1441)),(860,(1,987),(1,833)),(871,(1,1925),(1,198)),(885,(1,1844),(1,239)),(890,(1,1549),(1,402)),(947,(1,1822),(1,249)),(994,(1,852),(1,968))] ([(7,1,317),(8,1,2089),(22,0,127),(23,1,3209),(25,1,3571),(27,0,181),(35,0,239),(44,1,257),(48,1,26539),(69,0,311),(73,0,101),(74,1,181),(84,1,127),(113,0,479),(136,1,1129),(143,1,593),(164,1,14843),(166,1,457),(183,0,11971),(223,0,947),(245,0,109),(246,1,509),(279,1,601),(281,1,4591),(289,1,4657),(300,1,101),(306,0,103),(345,1,479),(355,1,163),(365,0,461),(366,0,103),(368,1,22109),(385,1,277),(400,1,8311),(439,0,241),(442,0,1061),(451,0,251),(466,1,251),(484,0,811),(486,1,1249),(501,0,46957),(503,0,619),(504,0,2689),(525,0,331),(528,1,49057),(543,0,151),(567,0,367),(579,1,2203),(614,0,233),(635,0,46141)] ++ [(648,1,191),(684,1,877),(688,1,421),(690,1,2399),(708,0,113),(726,1,491),(729,1,229),(739,0,113),(750,0,251),(765,0,373),(766,0,51137),(767,0,229),(768,1,727),(786,1,197),(787,0,157),(797,1,139),(807,1,211),(808,0,101),(846,0,223),(850,1,349),(862,1,263),(868,1,107),(884,1,101),(907,1,109),(916,1,4657),(920,1,1279),(941,0,4603),(942,1,113),(943,0,1721),(981,0,881),(983,0,643),(985,1,107),(986,1,179),(992,0,379),(1010,0,199),(1023,0,599)])
private def ps_76 : List ℕ := [3,5,7,11,13,17,19,23,29,31,127]
private def ent_76 : Bool := checkEntryFast primeTree 6 2533 76 ps_76 (0,113) [(9,(1,99),(1,2118)),(44,(1,183),(1,1950)),(48,(1,37),(1,2328)),(60,(1,462),(1,1458)),(62,(1,1017),(1,789)),(72,(1,35),(1,2331)),(84,(1,149),(1,2008)),(114,(1,400),(1,1535)),(130,(1,38),(1,2325)),(194,(1,120),(1,2062)),(204,(1,366),(1,1596)),(209,(1,525),(1,1363)),(329,(1,487),(1,1416)),(331,(1,1073),(1,755)),(380,(1,1237),(1,605)),(387,(1,504),(1,1384)),(437,(1,1524),(1,408)),(466,(1,592),(1,1253)),(501,(1,1959),(1,179)),(515,(1,223),(1,1856)),(541,(1,1065),(1,760)),(635,(1,2016),(1,145)),(640,(0,0),(1,2426)),(667,(1,1528),(1,406)),(739,(1,1415),(1,488)),(765,(1,2263),(1,49)),(768,(1,9),(1,2450)),(780,(1,238),(1,1825)),(848,(1,160),(1,1984)),(863,(1,2282),(1,47)),(871,(1,1913),(1,198)),(874,(1,977),(1,823)),(906,(1,493),(1,1406)),(966,(1,939),(1,866)),(986,(1,1476),(1,442)),(994,(1,852),(1,951)),(1006,(1,2006),(1,151)),(1020,(1,1943),(1,187))] ([(0,1,113),(4,1,2963),(8,1,101),(20,1,1823),(22,0,127),(45,0,109),(71,0,1327),(73,0,173),(74,1,107),(75,0,461),(85,0,691),(96,1,241),(109,0,2659),(113,0,139),(127,0,643),(144,1,313),(145,1,269),(146,1,18637),(157,1,613),(159,0,173),(166,1,331),(167,0,157),(181,1,397),(235,1,251),(251,0,157),(261,1,20341),(279,1,601),(281,1,4591),(289,0,167),(306,0,103),(326,0,131),(345,1,479),(347,0,1999),(355,1,163),(365,0,101),(366,0,103),(367,0,33503),(371,1,103),(385,1,277),(403,0,263),(422,0,577),(427,0,5783),(438,0,233),(439,0,269),(443,0,15061),(464,1,241),(476,0,263),(484,0,811),(485,1,197),(503,0,139)] ++ [(512,1,523),(527,0,3697),(528,1,337),(552,1,317),(555,0,1579),(567,0,313),(579,1,2203),(588,1,1597),(606,1,109),(617,0,2333),(619,1,277),(631,0,41467),(644,1,103),(651,1,1033),(666,1,197),(672,1,54011),(689,0,1283),(691,0,6163),(701,0,12899),(703,0,15607),(730,1,821),(750,0,251),(771,1,5483),(797,1,139),(804,1,401),(805,0,331),(806,1,311),(820,0,601),(822,1,463),(832,1,191),(844,1,3001),(846,0,223),(850,1,107),(885,0,929),(916,1,503),(943,0,613),(958,0,457),(959,0,719),(969,1,379),(980,0,1213),(983,0,28027),(985,1,107),(992,0,379),(1011,0,197),(1023,0,587)])
private def ps_77 : List ℕ := [3,5,7,11,13,17,19,23,29,37,107]
private def ent_77 : Bool := checkEntryFast primeTree 6 2533 77 ps_77 (1,2521) [(0,(1,0),(1,2521)),(46,(1,545),(1,1325)),(53,(1,680),(1,1149)),(81,(1,252),(1,1812)),(83,(1,675),(1,1154)),(84,(1,149),(1,2010)),(142,(1,491),(1,1412)),(144,(1,26),(1,2351)),(234,(1,801),(1,999)),(257,(1,53),(1,2244)),(309,(1,1027),(1,782)),(313,(1,980),(1,822)),(335,(1,1693),(1,312)),(368,(1,257),(1,1793)),(375,(1,2082),(1,116)),(377,(1,1490),(1,432)),(402,(1,314),(1,1690)),(411,(1,1594),(1,367)),(445,(1,2007),(1,150)),(462,(1,1289),(1,569)),(545,(1,166),(1,1977)),(570,(1,738),(1,1092)),(576,(1,14),(1,2417)),(585,(1,423),(1,1503)),(609,(1,392),(1,1557)),(623,(1,2064),(1,118)),(674,(1,273),(1,1771)),(688,(1,218),(1,1876)),(768,(1,9),(1,2451)),(780,(1,238),(1,1827)),(822,(1,1140),(1,687)),(824,(1,481),(1,1420)),(860,(1,987),(1,813)),(877,(1,1830),(1,236)),(918,(1,1059),(1,765)),(939,(1,1845),(1,231)),(973,(1,1766),(1,277)),(1003,(1,2172),(1,80))] ([(3,1,331),(4,1,167),(8,1,1832471),(15,0,373),(20,1,1153),(34,1,236449),(44,1,461),(48,1,359),(79,1,263),(86,1,4817),(95,1,173),(96,1,9281),(114,1,109),(163,0,157),(164,1,6991),(175,0,28541),(184,0,353),(186,1,317),(191,0,167),(197,1,1453),(213,0,827),(222,0,3001),(227,0,1499),(230,0,241),(250,1,373),(273,1,32719),(282,1,563),(288,1,4903),(290,1,191),(295,1,337),(297,0,149),(299,1,883),(300,1,139),(409,1,1289),(419,1,227),(442,1,197),(448,1,150343),(453,0,101),(476,1,101),(495,0,16091),(506,1,127),(528,1,53161),(533,0,163),(537,1,4273),(539,1,151),(547,0,229),(554,1,3329),(581,1,2339),(612,1,4721),(634,0,167)] ++ [(644,1,149),(648,1,36929),(671,0,2677),(672,1,3463),(679,1,269),(681,1,2111),(693,0,1231),(708,0,113),(710,0,103),(719,0,569),(750,1,103),(754,0,4129),(759,0,719),(764,1,257),(770,1,137),(775,1,467),(798,1,127),(806,1,599),(808,0,101),(810,1,193),(820,0,601),(831,0,22993),(843,1,113),(848,1,1973),(853,1,821),(857,1,173),(867,1,107),(884,1,509),(895,0,757),(899,0,547),(900,0,137),(906,0,137),(909,1,349),(920,1,2591),(927,0,163),(961,0,401),(963,1,389),(994,0,1619),(1013,0,11057),(1015,0,269)])
private def ps_78 : List ℕ := [3,5,7,11,13,17,19,23,29,31,47]
private def ent_78 : Bool := checkEntryFast primeTree 6 2533 78 ps_78 (0,0) [(9,(0,0),(1,2118)),(17,(1,57),(1,2133)),(20,(1,46),(1,2184)),(44,(1,183),(1,1788)),(48,(1,37),(1,2230)),(62,(1,1017),(1,625)),(126,(1,1514),(1,315)),(136,(0,0),(1,2260)),(156,(1,410),(1,1344)),(161,(1,163),(1,1823)),(163,(1,492),(1,1206)),(164,(1,132),(1,1910)),(170,(1,403),(1,1351)),(197,(1,452),(1,1282)),(204,(1,366),(1,1422)),(230,(1,810),(1,806)),(246,(1,1381),(1,387)),(273,(1,141),(1,1887)),(370,(1,661),(1,963)),(375,(1,1962),(1,116)),(391,(1,887),(1,744)),(411,(1,1418),(1,367)),(448,(1,61),(1,2121)),(497,(1,1183),(1,510)),(533,(1,399),(1,1360)),(641,(1,96),(1,2013)),(672,(1,59),(1,2127)),(693,(1,1283),(1,450)),(780,(1,238),(1,1661)),(804,(1,216),(1,1719)),(817,(1,572),(1,1088)),(834,(1,197),(1,1755)),(872,(1,433),(1,1297)),(874,(1,977),(1,653)),(890,(1,1549),(1,299)),(920,(1,428),(1,1309)),(953,(1,1597),(1,274)),(966,(1,939),(1,686)),(997,(1,1565),(1,285))] ([(8,1,241589),(10,1,109),(15,1,347),(22,0,127),(29,0,241),(55,1,139),(60,1,1979),(83,0,179),(84,1,181),(96,1,2393),(101,0,103),(114,1,619),(128,1,2309),(130,1,163),(133,0,157),(144,1,1327),(153,1,4481),(194,1,293),(206,1,919),(215,1,157),(255,0,14779),(259,1,1223),(288,1,199),(299,1,883),(300,1,139),(302,1,283),(306,0,103),(335,0,5003),(357,0,829),(368,1,1097),(377,1,241),(400,1,677),(414,1,317),(419,1,227),(429,0,1579),(431,0,421),(442,0,1061),(445,1,107),(453,0,277),(459,1,151),(486,0,163),(488,1,149),(495,0,181),(512,1,457),(514,1,432931),(537,1,223),(539,1,151),(547,1,433),(583,1,1031),(590,0,1103)] ++ [(606,1,419),(609,0,241),(614,0,233),(630,0,467),(639,0,653),(640,1,103),(643,0,293),(666,1,113),(671,0,8059),(677,0,739),(679,1,269),(684,1,1367),(705,1,619),(708,0,113),(719,0,4871),(721,0,349),(745,1,101),(750,0,251),(757,0,1901),(759,0,51599),(768,1,14107),(779,0,1163),(806,1,113),(822,1,491),(843,1,113),(846,0,223),(855,1,131),(881,1,419),(895,0,659),(899,0,673),(906,1,131),(918,1,599),(933,0,1019),(961,1,719),(980,1,271),(991,0,10939),(992,0,379),(1003,0,853),(1015,0,331367),(1022,0,20219)])
private def ps_79 : List ℕ := [3,5,7,11,13,17,19,23,29,31,163]
private def ent_79 : Bool := checkEntryFast primeTree 6 2533 79 ps_79 (1,2525) [(0,(1,0),(1,2525)),(4,(1,7),(1,2462)),(9,(1,115),(1,2118)),(44,(1,183),(1,1982)),(60,(1,462),(1,1499)),(61,(1,1350),(1,559)),(71,(1,788),(1,1083)),(85,(1,706),(1,1170)),(109,(1,1281),(1,615)),(114,(1,400),(1,1582)),(126,(1,1514),(1,443)),(156,(1,410),(1,1568)),(167,(1,1304),(1,593)),(169,(1,622),(1,1269)),(171,(1,1255),(1,632)),(300,(1,350),(1,1666)),(302,(1,839),(1,1015)),(370,(1,661),(1,1214)),(387,(1,536),(1,1384)),(403,(1,1042),(1,812)),(427,(1,1617),(1,379)),(443,(1,2063),(1,135)),(448,(1,61),(1,2240)),(541,(1,1114),(1,760)),(549,(1,541),(1,1376)),(552,(1,85),(1,2177)),(588,(1,293),(1,1775)),(589,(1,1028),(1,824)),(612,(1,266),(1,1815)),(631,(1,2068),(1,130)),(690,(1,576),(1,1320)),(767,(1,2470),(1,5)),(834,(1,197),(1,1956)),(885,(1,1868),(1,239)),(943,(1,2277),(1,52)),(959,(1,2455),(1,10)),(1006,(1,2006),(1,169)),(1020,(1,1943),(1,206))] ([(8,1,32573),(10,1,197),(11,1,16007),(22,0,127),(25,0,109),(35,1,349),(62,1,727),(96,1,3733),(111,0,1303),(127,0,103),(128,1,56149),(130,1,263),(141,1,113),(144,1,107),(146,1,15121),(159,0,227),(164,1,131),(204,1,2143),(206,0,179),(211,0,3163),(230,1,2447),(245,0,13999),(246,1,293),(247,0,179),(249,0,353),(261,1,20341),(277,0,373),(279,1,601),(288,1,56921),(304,1,2999),(324,1,48883),(326,0,131),(345,1,479),(347,0,157),(353,1,157),(366,0,103),(368,1,1123),(371,1,103),(383,0,113),(421,1,919),(423,1,131),(440,0,977),(451,0,1423),(464,1,39799),(476,0,263),(484,0,811),(486,1,1069),(501,0,107),(503,0,7151),(504,0,2689)] ++ [(512,1,139),(525,0,239),(543,0,11789),(548,1,3761),(551,0,379),(567,0,21661),(576,1,19423),(577,1,743),(579,1,2203),(590,0,1103),(614,0,233),(630,0,467),(640,1,521),(651,1,1033),(660,1,4373),(662,1,107),(665,1,101),(688,1,7349),(689,1,239),(700,1,1217),(703,0,421),(739,0,149),(764,0,1093),(765,0,2269),(769,1,163),(771,1,5483),(798,1,131),(804,1,109),(809,0,811),(826,0,883),(827,1,149),(832,1,281),(847,0,137),(848,1,39827),(862,0,9781),(868,1,11867),(871,0,109),(900,0,137),(907,1,109),(941,0,1531),(942,0,1049),(946,0,821),(969,1,379),(970,1,727),(981,0,5557),(983,0,563),(985,1,107),(1008,1,349),(1011,0,8693)])
private def ps_80 : List ℕ := [3,5,7,11,13,17,19,23,29,31,71]
private def ent_80 : Bool := checkEntryFast primeTree 6 2533 80 ps_80 (0,109) [(8,(1,6),(1,2441)),(17,(1,70),(1,2133)),(19,(1,289),(1,1637)),(43,(1,654),(1,1076)),(44,(1,183),(1,1851)),(114,(1,400),(1,1445)),(126,(1,1514),(1,355)),(136,(0,0),(1,2305)),(164,(1,132),(1,1967)),(166,(1,427),(1,1386)),(217,(1,935),(1,763)),(230,(1,810),(1,888)),(288,(1,21),(1,2349)),(304,(1,89),(1,2075)),(361,(1,844),(1,865)),(380,(1,1237),(1,530)),(389,(1,420),(1,1397)),(453,(1,799),(1,894)),(466,(1,592),(1,1139)),(495,(1,2289),(1,34)),(497,(1,1264),(1,510)),(499,(1,1871),(1,174)),(576,(1,14),(1,2385)),(581,(1,404),(1,1440)),(637,(1,1930),(1,148)),(662,(1,667),(1,1045)),(666,(1,630),(1,1098)),(671,(1,1991),(1,124)),(672,(1,59),(1,2168)),(719,(1,1941),(1,146)),(721,(1,673),(1,1040)),(779,(1,780),(1,921)),(824,(1,481),(1,1303)),(844,(1,505),(1,1272)),(906,(1,493),(1,1293)),(933,(1,1161),(1,571)),(937,(1,1120),(1,611)),(986,(1,1476),(1,377)),(997,(1,1641),(1,285)),(1003,(1,2115),(1,80))] ([(0,1,109),(4,1,433),(22,0,127),(39,0,101),(72,1,8803),(74,1,131),(77,1,211),(84,1,3911),(95,1,173),(96,1,12907),(101,0,659),(135,0,127),(146,1,151),(151,1,823),(175,0,347),(184,0,353),(189,0,389),(194,1,101),(203,0,379),(204,1,1303),(206,0,179),(227,0,181),(232,1,11059),(255,0,103),(275,1,859),(287,0,127),(293,0,461),(295,1,337),(306,0,103),(309,1,331),(326,0,131),(366,1,367),(391,0,241),(393,1,601),(411,0,3463),(414,0,107),(417,0,269),(419,1,227),(422,0,577),(429,0,131),(440,0,977),(448,1,149),(459,1,151),(471,0,1487),(484,0,811),(488,1,1669),(512,1,1619),(514,1,114001),(533,0,193),(552,1,139)] ++ [(583,1,1031),(590,0,1103),(603,1,239),(609,0,173),(618,1,823),(623,0,167),(634,0,131),(640,1,1381),(650,0,107),(660,1,4219),(690,1,271),(702,0,13159),(705,1,619),(708,0,113),(717,1,193),(726,1,1013),(738,1,1361),(745,1,101),(750,0,251),(768,1,8641),(769,1,163),(775,0,379),(777,1,101),(798,0,367),(804,1,14281),(817,0,139),(831,0,317),(843,1,113),(846,1,449),(867,1,107),(872,1,4603),(874,1,167),(881,1,419),(916,1,4259),(927,0,2273),(942,1,139),(963,1,389),(980,0,1213),(989,0,487),(991,0,173),(992,0,379),(994,1,503),(1008,1,967),(1010,1,149),(1015,0,104659)])
private def ps_81 : List ℕ := [3,5,7,11,13,17,19,23,29,37,79]
private def ent_81 : Bool := checkEntryFast primeTree 6 2533 81 ps_81 (1,2520) [(0,(1,0),(1,2520)),(128,(1,3),(1,2475)),(145,(1,214),(1,1838)),(159,(1,1785),(1,237)),(232,(1,317),(1,1636)),(265,(1,190),(1,1884)),(288,(1,21),(1,2366)),(290,(1,119),(1,2030)),(305,(1,435),(1,1436)),(317,(1,1571),(1,349)),(324,(1,97),(1,2089)),(330,(1,347),(1,1578)),(400,(1,75),(1,2153)),(512,(1,2),(1,2492)),(515,(1,200),(1,1856)),(543,(1,1649),(1,310)),(548,(1,93),(1,2100)),(555,(1,984),(1,770)),(570,(1,738),(1,1023)),(588,(1,293),(1,1678)),(612,(1,266),(1,1731)),(613,(1,845),(1,909)),(640,(0,0),(1,2410)),(667,(1,1481),(1,406)),(684,(1,601),(1,1182)),(703,(1,2318),(1,33)),(713,(1,731),(1,1034)),(731,(1,1919),(1,175)),(752,(1,471),(1,1378)),(849,(1,618),(1,1168)),(850,(1,517),(1,1319)),(860,(1,987),(1,766)),(868,(1,468),(1,1385)),(872,(1,433),(1,1439)),(886,(1,1622),(1,328)),(920,(1,428),(1,1449)),(957,(1,2154),(1,73)),(1005,(1,2119),(1,87)),(1006,(1,2026),(1,122)),(1020,(1,1943),(1,162))] (([(4,1,11069),(5,1,101),(8,1,263),(20,1,4969),(27,0,317),(34,1,1933),(44,1,193),(48,1,28703),(60,1,2089),(61,1,239),(69,1,509),(72,1,4073),(91,0,4621),(97,1,149),(99,1,593),(109,0,317),(110,1,1237),(111,0,367),(127,0,16189),(131,0,107),(136,1,293),(143,1,593),(144,1,431),(156,1,269),(169,0,457),(171,0,101),(181,0,137),(195,1,1289),(211,0,199),(222,1,139),(230,0,241),(234,1,263),(247,0,23557),(263,1,239),(277,1,563),(279,1,601),(281,1,101),(289,1,577),(300,1,1579),(325,1,1009),(331,0,103),(370,1,1471),(371,1,103),(381,0,2833),(383,0,167),(397,1,421),(402,1,9391),(421,1,151),(423,1,131),(425,0,419)] ++ [(427,0,113),(442,1,113),(443,0,107),(484,0,811),(503,0,373),(504,1,479),(528,1,113),(542,0,347),(551,0,3559),(567,0,977),(576,1,797),(593,1,2927),(606,0,383),(629,1,109),(631,0,3011),(633,1,337),(634,0,167),(635,0,293),(648,1,46639),(651,1,1033),(660,1,157),(661,0,2011),(700,1,709),(709,1,3169),(729,1,809),(739,0,1129),(749,0,127),(764,1,293),(766,0,389),(770,1,173),(780,1,6263),(781,1,103),(807,1,211),(809,1,1069),(821,1,251),(822,1,149),(824,1,1153),(827,1,149),(832,1,1607),(847,0,3967),(848,1,503),(863,0,76511),(870,0,3863),(873,1,179),(907,1,109),(917,0,499),(918,1,263),(945,0,467),(958,0,251),(959,0,34673)]) ++ [(965,1,269),(970,1,613),(980,0,1213),(983,0,103),(994,0,1619),(995,0,911),(1010,1,467),(1011,0,1801)])
private def ps_82 : List ℕ := [3,5,7,11,13,17,19,23,29,31,167]
private def ent_82 : Bool := checkEntryFast primeTree 6 2533 82 ps_82 (0,235919) [(13,(1,381),(1,1615)),(19,(1,370),(1,1637)),(37,(1,356),(1,1662)),(39,(1,847),(1,1014)),(96,(1,29),(1,2363)),(114,(1,400),(1,1588)),(126,(1,1514),(1,447)),(156,(1,410),(1,1574)),(161,(1,262),(1,1823)),(164,(1,132),(1,2069)),(194,(1,120),(1,2095)),(197,(1,620),(1,1282)),(230,(1,810),(1,1051)),(300,(1,350),(1,1671)),(368,(1,257),(1,1837)),(380,(1,1237),(1,652)),(400,(1,75),(1,2203)),(411,(1,1640),(1,367)),(453,(1,952),(1,894)),(488,(1,538),(1,1393)),(512,(1,2),(1,2500)),(514,(1,22),(1,2383)),(552,(1,85),(1,2185)),(581,(1,516),(1,1440)),(588,(1,293),(1,1780)),(609,(1,439),(1,1523)),(623,(1,2099),(1,118)),(641,(1,167),(1,2013)),(662,(1,667),(1,1212)),(721,(1,818),(1,1040)),(768,(1,9),(1,2458)),(780,(1,238),(1,1874)),(832,(1,43),(1,2324)),(844,(1,505),(1,1448)),(872,(1,433),(1,1527)),(890,(1,1549),(1,422)),(933,(1,1331),(1,571)),(939,(1,1891),(1,231)),(994,(1,852),(1,1006)),(1003,(1,2198),(1,80)),(1020,(1,1943),(1,208))] ([(0,1,235919),(4,1,139),(8,1,1216717),(10,1,15277),(29,0,127),(57,0,367),(59,0,5233),(60,1,4889),(62,1,419),(72,1,3331),(81,1,823),(84,1,331),(95,1,173),(107,0,101),(130,1,401),(135,1,3793),(136,1,40231),(137,1,7393),(163,0,419),(170,1,857),(175,0,223),(243,0,839),(275,0,449),(288,1,26029),(302,1,103),(313,1,311),(333,0,163),(357,1,269),(366,1,137),(377,1,241),(391,0,1279),(407,1,109),(419,1,227),(431,0,1471),(445,1,107),(448,1,76757),(459,1,151),(466,1,569),(476,0,263),(484,0,811),(486,0,163),(495,0,137),(504,0,2689),(528,1,1061),(535,0,521),(537,1,223),(547,1,433),(561,0,103),(575,0,947),(583,1,1031)] ++ [(606,0,2671),(634,0,131),(640,1,1873),(644,1,123653),(671,0,467),(672,1,1171),(684,1,409),(693,0,887),(700,0,181),(702,0,13159),(719,0,8167),(730,1,139),(757,0,163),(759,0,1801),(775,1,467),(779,0,293),(798,0,367),(806,1,643),(808,0,101),(820,0,601),(834,1,557),(841,0,1381),(846,0,223),(850,1,6299),(855,1,131),(867,1,107),(881,1,419),(884,0,103),(895,0,151),(916,1,4733),(918,0,193),(920,1,9721),(937,0,593),(953,0,1709),(961,1,719),(963,1,389),(992,0,379)])
private def ps_83 : List ℕ := [3,5,7,11,13,17,19,23,31,37,251]
private def ent_83 : Bool := checkEntryFast primeTree 6 2533 83 ps_83 (1,2527) [(0,(1,0),(1,2527)),(114,(1,419),(1,1668)),(118,(1,949),(1,1016)),(144,(1,26),(1,2403)),(172,(1,403),(1,1694)),(186,(1,876),(1,1119)),(196,(1,120),(1,2164)),(198,(1,426),(1,1654)),(225,(1,596),(1,1433)),(250,(1,1371),(1,645)),(288,(1,21),(1,2437)),(313,(1,1152),(1,838)),(330,(1,347),(1,1787)),(346,(1,750),(1,1256)),(350,(1,1403),(1,623)),(393,(1,553),(1,1488)),(464,(1,221),(1,2002)),(503,(1,2373),(1,39)),(516,(1,22),(1,2419)),(523,(1,691),(1,1321)),(539,(1,1244),(1,760)),(641,(1,194),(1,2041)),(657,(1,482),(1,1579)),(661,(1,1067),(1,917)),(685,(1,1632),(1,446)),(694,(1,1245),(1,759)),(752,(1,471),(1,1604)),(793,(1,913),(1,1077)),(810,(1,566),(1,1471)),(847,(1,2067),(1,178)),(854,(1,1105),(1,886)),(871,(1,2035),(1,198)),(876,(1,977),(1,988)),(894,(1,2103),(1,157)),(908,(1,493),(1,1566)),(943,(1,2332),(1,52)),(972,(1,901),(1,1089)),(983,(1,2299),(1,67)),(990,(1,2048),(1,191)),(1005,(1,2234),(1,87)),(1008,(1,764),(1,1241))] ([(1,1,263),(17,1,16097),(19,1,281),(21,0,457),(23,0,787),(30,0,503),(34,1,359),(41,0,331),(67,1,167),(71,0,229),(72,1,50101),(87,0,157),(96,1,191),(105,0,449),(116,1,199),(127,0,137),(128,1,953),(136,1,2281),(139,0,1171),(148,1,509),(155,1,613),(179,1,397),(183,0,16657),(201,0,439),(217,0,3593),(232,1,127),(243,0,1381),(275,0,1543),(290,1,1607),(304,1,26903),(308,0,103),(317,0,3793),(325,1,1009),(354,1,1409),(358,0,1483),(365,1,139),(381,0,3041),(397,1,421),(400,1,15269),(421,1,151),(440,0,977),(444,0,1061),(448,1,41843),(470,0,2029),(497,0,137),(504,0,2689),(512,1,846779),(521,1,109),(528,1,96527),(543,0,1889)] ++ [(547,0,241),(552,1,139),(567,0,8209),(576,1,6659),(589,0,1123),(598,0,523),(620,1,6451),(625,1,173),(631,0,113),(634,1,877),(640,1,6733),(648,1,9533),(652,0,107),(688,1,11197),(699,0,6199),(703,0,2237),(705,1,151),(709,0,443),(732,0,137),(740,1,467),(745,1,149),(754,1,433),(758,0,10627),(767,0,1753),(786,1,1889),(788,1,2297),(795,1,139),(814,1,839),(821,1,251),(836,1,709),(841,1,107),(850,1,4759),(883,0,163),(890,1,157),(917,0,151),(920,1,131),(922,1,127),(939,0,463),(948,0,821),(957,0,419),(959,0,2633),(961,1,439),(965,1,269),(970,0,1399),(994,0,1619),(1023,0,1021)])
private def ps_84 : List ℕ := [3,5,7,11,13,17,19,23,29,31,41]
private def ent_84 : Bool := checkEntryFast primeTree 6 2533 84 ps_84 (0,0) [(1,(1,11),(1,2379)),(8,(1,6),(1,2413)),(17,(1,54),(1,2133)),(19,(1,242),(1,1637)),(37,(1,225),(1,1662)),(48,(1,37),(1,2219)),(57,(1,506),(1,1162)),(62,(1,1017),(1,598)),(114,(1,400),(1,1329)),(136,(0,0),(1,2239)),(144,(1,26),(1,2265)),(164,(1,132),(1,1888)),(166,(1,427),(1,1286)),(217,(1,848),(1,763)),(246,(1,1381),(1,371)),(300,(1,350),(1,1431)),(361,(1,747),(1,865)),(400,(1,75),(1,2057)),(448,(1,61),(1,2107)),(453,(1,713),(1,894)),(497,(1,1156),(1,510)),(509,(1,2189),(0,0)),(521,(1,125),(1,1911)),(575,(1,1972),(1,101)),(581,(1,346),(1,1440)),(623,(1,1923),(1,118)),(639,(1,2250),(1,30)),(666,(1,630),(1,978)),(721,(1,578),(1,1040)),(738,(1,533),(1,1123)),(757,(1,1721),(1,202)),(779,(1,684),(1,921)),(786,(1,227),(1,1658)),(806,(1,573),(1,1052)),(844,(1,505),(1,1164)),(860,(1,987),(1,626)),(872,(1,433),(1,1266)),(933,(1,1054),(1,571)),(937,(1,997),(1,611)),(953,(1,1569),(1,274)),(970,(1,901),(1,704)),(994,(1,852),(1,756))] ([(3,1,331),(4,1,503),(20,1,409),(22,0,127),(29,1,421),(39,0,643),(44,1,251),(59,0,127),(72,1,4229),(77,1,211),(79,1,263),(95,1,173),(96,1,1931),(107,0,631),(117,0,199),(128,1,113),(130,1,136601),(135,0,461),(137,1,7393),(146,1,1777),(170,1,4583),(184,0,353),(191,0,349),(227,0,307),(230,1,109),(232,1,269),(241,0,983),(287,0,1201),(295,1,337),(306,0,103),(324,1,17981),(326,0,131),(357,0,107),(377,1,241),(417,1,191),(429,0,1997),(431,0,293),(438,0,233),(442,0,1061),(459,1,151),(466,1,347),(471,0,3449),(476,0,263),(488,1,103),(499,0,4349),(511,0,121343),(535,0,2141),(537,0,139),(539,1,151),(547,1,433)] ++ [(552,1,6133),(588,1,191),(618,1,1451),(634,0,131),(650,0,107),(662,1,569),(672,1,313),(688,1,1129),(690,1,379),(700,0,181),(705,1,619),(708,0,113),(717,1,193),(745,1,101),(750,0,251),(759,0,101),(766,0,51137),(768,1,487),(773,1,229),(775,1,467),(798,1,167),(808,0,101),(817,0,223),(826,0,883),(831,0,461),(841,0,347),(843,1,113),(846,1,443),(855,1,131),(862,1,179),(867,1,107),(868,1,3719),(881,1,419),(884,1,599),(900,0,137),(916,1,1231),(918,1,677),(939,0,10343),(942,0,1049),(946,1,1039),(961,1,719),(991,0,787),(997,0,6421),(1003,0,25469),(1015,0,4339)])
private def ps_85 : List ℕ := [3,5,7,11,13,17,19,23,29,37,127]
private def ent_85 : Bool := checkEntryFast primeTree 6 2533 85 ps_85 (1,2523) [(0,(1,0),(1,2523)),(71,(1,779),(1,1083)),(72,(1,35),(1,2340)),(84,(1,149),(1,2028)),(114,(1,419),(1,1535)),(145,(1,253),(1,1838)),(181,(1,1153),(1,705)),(183,(1,1811),(1,263)),(223,(1,2181),(1,84)),(231,(1,1750),(1,303)),(232,(1,317),(1,1717)),(233,(1,1029),(1,804)),(234,(1,801),(1,1036)),(261,(1,246),(1,1842)),(288,(1,21),(1,2392)),(317,(1,1651),(1,349)),(346,(1,750),(1,1115)),(354,(1,322),(1,1712)),(367,(1,2123),(1,104)),(426,(1,696),(1,1166)),(438,(1,1299),(1,584)),(462,(1,1289),(1,597)),(551,(1,1131),(1,732)),(570,(1,738),(1,1124)),(612,(1,266),(1,1808)),(613,(1,924),(1,909)),(635,(1,2036),(1,145)),(691,(1,1507),(1,436)),(750,(1,1736),(1,307)),(833,(1,323),(1,1709)),(863,(1,2296),(1,47)),(905,(1,697),(1,1163)),(940,(1,931),(1,896)),(943,(1,2268),(1,52)),(945,(1,1190),(1,671)),(947,(1,1840),(1,249)),(957,(1,2199),(1,73)),(995,(1,1783),(1,282)),(1006,(1,2026),(1,151)),(1011,(1,2167),(1,86)),(1023,(1,2509),(1,1))] ([(4,1,563),(7,0,449),(8,1,193),(9,1,2441),(20,1,1447),(35,0,197),(44,1,2953),(48,1,181003),(85,0,691),(91,0,139),(99,0,547),(109,0,2659),(111,0,1031),(125,1,127),(128,1,4657),(142,1,313),(143,1,593),(146,1,18637),(157,1,199),(184,0,353),(209,1,5189),(222,1,131),(247,0,571),(279,1,601),(281,1,101),(289,0,167),(304,1,20357),(324,1,17573),(326,0,401),(347,0,8627),(355,1,163),(365,1,139),(366,0,1847),(368,1,211),(383,0,811),(397,1,421),(402,1,271),(439,0,1033),(440,0,977),(441,0,193),(448,1,2161),(461,0,233),(464,1,1877),(484,0,811),(503,0,199),(504,1,937),(506,0,449),(553,0,599),(554,1,659),(565,1,461)] ++ [(576,1,331),(579,0,421),(606,1,109),(633,1,337),(644,1,263),(645,0,149),(648,1,577),(661,0,109),(672,1,1319),(684,1,2683),(708,0,113),(710,0,103),(739,0,541),(749,0,811),(752,1,2113),(754,0,4129),(764,0,1093),(768,1,2837),(770,1,1907),(771,1,5483),(780,1,257),(781,1,103),(806,1,311),(807,1,211),(808,0,101),(820,0,601),(822,1,463),(824,1,6343),(848,1,223),(850,1,107),(871,0,2939),(874,0,1433),(885,0,929),(900,0,137),(906,0,137),(907,1,109),(958,0,251),(964,0,107),(966,0,353),(983,0,157),(992,0,379),(993,1,557),(994,0,1619),(1005,0,1217),(1008,1,3517),(1021,0,577)])
private def ps_86 : List ℕ := [3,5,7,11,13,17,19,23,29,31,59]
private def ent_86 : Bool := checkEntryFast primeTree 6 2533 86 ps_86 (0,1031) [(5,(0,0),(1,2085)),(13,(1,283),(1,1615)),(17,(1,64),(1,2133)),(43,(1,627),(1,1076)),(48,(1,37),(1,2256)),(83,(1,556),(1,1154)),(117,(1,1030),(1,647)),(130,(1,38),(1,2246)),(136,(0,0),(1,2286)),(156,(1,410),(1,1388)),(161,(1,181),(1,1823)),(175,(1,1686),(1,247)),(191,(1,2117),(1,72)),(227,(1,936),(1,735)),(243,(1,1511),(1,339)),(293,(1,455),(1,1316)),(304,(1,89),(1,2052)),(333,(1,902),(1,769)),(368,(1,257),(1,1659)),(448,(1,61),(1,2147)),(466,(1,592),(1,1109)),(511,(1,2453),(1,4)),(523,(1,456),(1,1310)),(548,(1,93),(1,2045)),(575,(1,2021),(1,101)),(576,(1,14),(1,2372)),(612,(1,266),(1,1648)),(641,(1,106),(1,2013)),(677,(1,761),(1,906)),(688,(1,218),(1,1753)),(719,(1,1912),(1,146)),(747,(1,1816),(1,184)),(759,(1,2212),(1,44)),(817,(1,612),(1,1088)),(850,(1,489),(1,1258)),(868,(1,468),(1,1296)),(890,(1,1549),(1,319)),(916,(1,459),(1,1307)),(927,(1,2191),(1,50)),(953,(1,1634),(1,274)),(966,(1,939),(1,733)),(1008,(1,764),(1,905)),(1015,(1,2369),(1,15))] ([(0,1,1031),(3,1,331),(4,1,293),(10,1,677),(15,0,1321),(22,0,127),(55,1,139),(59,0,3181),(62,1,293),(72,1,1607),(81,1,823),(84,1,541),(93,1,751),(95,1,173),(96,1,6553),(114,1,103),(133,1,107),(135,1,3793),(146,1,409),(151,1,823),(153,0,193),(166,1,127),(184,0,353),(194,1,149),(197,0,571),(204,1,4993),(241,1,103),(287,0,401),(288,1,181),(295,1,337),(306,0,103),(309,1,331),(324,1,197),(335,0,277),(361,0,1223),(375,0,23563),(377,1,241),(407,1,109),(422,0,577),(438,1,137),(442,1,683),(445,1,107),(464,1,1447),(486,0,163),(495,0,1087),(528,1,122527),(539,1,151),(547,1,433),(561,0,149),(603,1,239)] ++ [(606,0,2671),(609,0,101),(639,0,4447),(644,1,191),(648,1,43781),(650,0,107),(671,0,35951),(684,1,2083),(693,0,1619),(708,0,113),(717,1,193),(726,1,229),(745,1,101),(750,1,197),(752,1,1031),(764,0,1093),(768,1,787),(773,1,229),(775,1,467),(780,1,397),(786,1,21317),(826,1,383),(831,0,101),(843,1,113),(848,1,5441),(855,1,131),(860,1,1277),(867,1,107),(881,1,419),(895,0,307),(900,0,137),(937,0,769),(958,0,457),(961,0,229),(963,1,389),(970,1,241),(986,1,199),(989,0,227),(991,0,271),(992,0,379),(994,1,1993),(997,0,283),(1003,0,13337)])
private def ps_87 : List ℕ := [3,5,7,11,13,17,19,23,29,31,61]
private def ent_87 : Bool := checkEntryFast primeTree 6 2533 87 ps_87 (1,2511) [(0,(1,0),(1,2511)),(4,(1,7),(1,2421)),(5,(1,83),(1,2085)),(8,(1,6),(1,2434)),(10,(1,51),(1,2186)),(48,(1,37),(1,2261)),(62,(1,1017),(1,662)),(73,(1,219),(1,1757)),(74,(1,168),(1,1859)),(84,(1,149),(1,1905)),(91,(1,1121),(1,583)),(130,(1,38),(1,2252)),(159,(1,1710),(1,237)),(167,(1,1112),(1,593)),(230,(1,810),(1,864)),(245,(1,1504),(1,345)),(288,(1,21),(1,2342)),(324,(1,97),(1,2040)),(367,(1,2020),(1,104)),(380,(1,1237),(1,511)),(403,(1,862),(1,812)),(439,(1,1971),(1,121)),(466,(1,592),(1,1116)),(515,(1,171),(1,1856)),(541,(1,914),(1,760)),(543,(1,1572),(1,310)),(588,(1,293),(1,1605)),(589,(1,853),(1,824)),(631,(1,1953),(1,130)),(640,(0,0),(1,2386)),(666,(1,630),(1,1071)),(667,(1,1401),(1,406)),(726,(1,1142),(1,564)),(768,(1,9),(1,2411)),(786,(1,227),(1,1732)),(804,(1,216),(1,1765)),(809,(1,649),(1,1035)),(834,(1,197),(1,1792)),(868,(1,468),(1,1302)),(872,(1,433),(1,1349)),(983,(1,2130),(1,67)),(1023,(1,2494),(1,1))] ([(20,1,457),(22,0,127),(23,1,3209),(45,1,127),(49,0,157),(60,1,149),(72,1,347),(75,1,2671),(87,0,199),(96,1,101),(99,1,593),(127,0,3449),(131,1,1669),(146,1,6779),(157,1,613),(164,1,103),(170,1,7523),(184,0,353),(223,0,907),(235,1,251),(261,1,20341),(263,1,239),(281,1,4591),(283,0,937),(289,1,4657),(300,1,1831),(304,1,197),(306,0,103),(326,0,131),(365,0,4391),(383,0,211),(414,0,107),(421,0,131),(437,0,227),(438,0,233),(443,0,11159),(448,1,229),(451,0,101),(464,1,103),(485,1,197),(488,1,107),(525,0,251),(548,1,10267),(552,1,167),(567,0,4129),(576,1,8753),(590,0,1103),(634,0,131),(635,0,163),(648,1,677)] ++ [(651,0,1181),(660,1,14717),(665,1,101),(672,1,3049),(688,1,24097),(689,0,743),(690,1,173),(691,0,1753),(729,1,229),(750,0,251),(764,0,1093),(767,0,257),(769,1,163),(771,1,5483),(797,1,139),(798,0,367),(805,1,307),(807,1,211),(827,1,149),(844,1,1153),(846,1,239),(862,0,9781),(900,0,137),(907,1,109),(940,1,601),(941,0,269),(942,0,1049),(958,0,457),(969,1,379),(980,0,1213),(981,0,809),(985,1,107),(992,0,379),(995,0,877),(1008,1,491),(1011,0,307),(1022,0,20219)])
private def ps_88 : List ℕ := [3,5,7,11,13,17,19,23,29,31,191]
private def ent_88 : Bool := checkEntryFast primeTree 6 2533 88 ps_88 (0,49547) [(1,(1,25),(1,2379)),(4,(1,7),(1,2467)),(20,(1,46),(1,2319)),(44,(1,183),(1,2003)),(62,(1,1017),(1,868)),(72,(1,35),(1,2355)),(74,(1,168),(1,2025)),(84,(1,149),(1,2054)),(96,(1,29),(1,2370)),(128,(1,3),(1,2490)),(139,(1,751),(1,1150)),(156,(1,410),(1,1601)),(191,(1,2226),(1,72)),(203,(1,1234),(1,677)),(217,(1,1137),(1,763)),(227,(1,1179),(1,735)),(232,(1,317),(1,1759)),(243,(1,1720),(1,339)),(246,(1,1381),(1,558)),(293,(1,610),(1,1316)),(302,(1,839),(1,1055)),(370,(1,661),(1,1247)),(389,(1,548),(1,1397)),(523,(1,616),(1,1310)),(552,(1,85),(1,2195)),(575,(1,2152),(1,101)),(609,(1,458),(1,1523)),(640,(0,0),(1,2443)),(641,(1,177),(1,2013)),(648,(1,68),(1,2233)),(719,(1,2059),(1,146)),(726,(1,1142),(1,758)),(759,(1,2329),(1,44)),(779,(1,946),(1,921)),(817,(1,807),(1,1088)),(916,(1,459),(1,1521)),(927,(1,2307),(1,50)),(937,(1,1314),(1,611)),(939,(1,1914),(1,231)),(953,(1,1826),(1,274)),(986,(1,1476),(1,497)),(997,(1,1806),(1,285)),(1003,(1,2207),(1,80)),(1020,(1,1943),(1,217))] ([(0,1,49547),(10,1,49451),(29,1,421),(48,1,1103),(59,0,149),(60,1,241),(67,1,7333),(79,1,263),(101,0,229),(107,0,653),(126,1,359),(133,0,233),(137,0,127),(146,1,199),(151,1,823),(175,0,28813),(184,0,353),(189,0,263),(204,1,283),(206,0,179),(215,1,157),(241,1,103),(275,1,859),(295,1,337),(313,1,311),(324,1,2837),(326,0,131),(357,1,269),(366,0,103),(368,1,1129),(393,1,601),(417,0,673),(419,1,227),(422,0,577),(429,0,2039),(440,0,977),(442,0,1061),(453,0,347),(464,1,2153),(471,0,5689),(476,0,263),(484,0,811),(486,0,163),(495,0,8053),(497,0,4787),(511,0,34127),(512,1,4793),(521,0,197),(537,1,223),(547,0,331)] ++ [(573,0,223),(576,1,641),(583,1,1031),(590,0,1103),(603,1,239),(630,0,467),(637,0,431),(650,0,107),(660,1,1549),(677,0,593),(688,1,43067),(690,1,359),(693,0,6569),(702,0,13159),(705,1,619),(717,1,193),(738,1,3049),(745,1,101),(747,0,139),(750,0,251),(764,0,1093),(777,1,101),(804,1,46229),(806,1,131),(826,1,877),(831,0,26711),(832,1,491),(844,1,1163),(855,1,131),(860,1,953),(867,1,107),(874,1,337),(884,0,103),(895,0,101),(899,0,197),(900,0,137),(906,1,2213),(918,1,479),(946,0,821),(961,1,719),(989,0,401),(992,0,379),(994,1,181),(1008,1,241),(1015,0,5003)])
private def ps_89 : List ℕ := [3,5,7,11,13,17,19,23,31,37,71]
private def ent_89 : Bool := checkEntryFast primeTree 6 2533 89 ps_89 (1,2519) [(0,(1,0),(1,2519)),(21,(1,289),(1,1676)),(48,(1,37),(1,2303)),(83,(1,604),(1,1170)),(114,(1,419),(1,1456)),(132,(1,38),(1,2295)),(146,(1,156),(1,1957)),(217,(1,935),(1,798)),(243,(1,1576),(1,345)),(286,(1,899),(1,850)),(288,(1,21),(1,2365)),(304,(1,89),(1,2105)),(346,(1,750),(1,998)),(350,(1,1403),(1,453)),(354,(1,322),(1,1623)),(383,(1,2346),(1,23)),(393,(1,395),(1,1488)),(426,(1,696),(1,1069)),(446,(1,1858),(1,195)),(448,(1,61),(1,2192)),(464,(1,221),(1,1810)),(468,(1,592),(1,1185)),(497,(1,1264),(1,539)),(499,(1,1904),(1,179)),(510,(1,2182),(1,63)),(512,(1,2),(1,2491)),(528,(1,18),(1,2375)),(582,(1,344),(1,1577)),(589,(1,889),(1,861)),(648,(1,68),(1,2163)),(674,(1,273),(1,1706)),(752,(1,471),(1,1372)),(770,(1,69),(1,2161)),(852,(1,489),(1,1345)),(871,(1,1853),(1,198)),(876,(1,977),(1,767)),(883,(1,1779),(1,239)),(890,(1,1581),(1,343)),(983,(1,2171),(1,67)),(990,(1,2048),(1,111)),(1005,(1,2115),(1,87)),(1008,(1,764),(1,982)),(1023,(1,2497),(1,1))] ([(8,1,446261),(12,1,6733),(17,1,16097),(23,1,3209),(30,0,503),(34,1,8689),(67,0,167),(72,1,349),(76,1,103),(87,0,499),(107,0,163),(111,0,2729),(118,1,1579),(127,0,28547),(143,1,593),(144,1,1699),(148,1,283),(159,0,2063),(167,0,607),(172,1,127),(177,1,4021),(184,0,353),(198,1,443),(225,0,109),(234,1,449),(250,1,151),(259,1,20341),(263,0,181),(275,0,257),(277,1,563),(279,1,601),(282,1,2777),(308,0,103),(317,0,101),(325,0,509),(334,0,439),(365,1,139),(368,1,853),(372,1,1103),(374,1,347),(381,0,359),(421,1,151),(440,0,977),(444,1,547),(461,0,1187),(470,1,499),(488,1,157),(503,0,227),(516,1,21283),(523,0,113)] ++ [(527,0,131),(539,0,1069),(543,0,821),(552,1,2357),(567,0,127),(576,1,647),(598,0,523),(601,1,263),(625,0,641),(629,1,109),(631,0,46993),(634,1,167),(640,1,971),(654,1,383),(657,0,179),(692,1,487),(703,0,367),(705,1,151),(718,0,389),(745,1,149),(754,0,4129),(758,1,107),(767,0,6791),(777,1,197),(781,1,103),(786,1,9281),(795,1,139),(803,1,307),(807,1,211),(810,1,3613),(824,1,2339),(832,1,269),(836,1,26267),(848,1,1493),(850,1,191),(863,0,293),(917,0,227),(920,1,101),(922,1,983),(948,1,317),(957,0,179),(965,1,269),(970,1,103),(979,0,4201),(994,1,113),(1001,1,229),(1021,0,443)])
private def ps_90 : List ℕ := [3,5,7,11,13,17,19,23,29,31,53]
private def ent_90 : Bool := checkEntryFast primeTree 6 2533 90 ps_90 (0,0) [(1,(1,13),(1,2379)),(37,(1,250),(1,1662)),(44,(1,183),(1,1803)),(48,(1,37),(1,2241)),(84,(1,149),(1,1882)),(114,(1,400),(1,1377)),(156,(1,410),(1,1367)),(163,(1,509),(1,1206)),(170,(1,403),(1,1375)),(189,(1,1583),(1,291)),(197,(1,465),(1,1282)),(217,(1,891),(1,763)),(232,(1,317),(1,1529)),(287,(1,1608),(1,279)),(300,(1,350),(1,1474)),(370,(1,661),(1,991)),(375,(1,1975),(1,116)),(389,(1,393),(1,1397)),(400,(1,75),(1,2090)),(464,(1,221),(1,1726)),(497,(1,1203),(1,510)),(511,(1,2446),(1,4)),(573,(1,1452),(1,362)),(581,(1,374),(1,1440)),(623,(1,1960),(1,118)),(637,(1,1883),(1,148)),(644,(1,78),(1,2077)),(648,(1,68),(1,2111)),(671,(1,1952),(1,124)),(684,(1,601),(1,1081)),(688,(1,218),(1,1734)),(721,(1,628),(1,1040)),(726,(1,1142),(1,550)),(738,(1,533),(1,1171)),(786,(1,227),(1,1703)),(804,(1,216),(1,1742)),(841,(1,577),(1,1099)),(860,(1,987),(1,664)),(874,(1,977),(1,672)),(920,(1,428),(1,1330)),(933,(1,1110),(1,571)),(937,(1,1062),(1,611)),(989,(1,2080),(1,77)),(1006,(1,2006),(1,102)),(1020,(1,1943),(1,129))] ([(10,1,773),(29,0,257),(39,0,311),(43,0,149),(55,1,139),(60,1,157),(67,1,7333),(72,1,131),(74,1,271),(79,1,263),(81,1,823),(96,1,39509),(107,0,521),(126,1,191),(128,1,349),(139,0,139),(144,1,229),(153,1,4481),(164,1,173),(166,1,2957),(184,0,353),(191,0,317),(206,1,331),(215,1,157),(230,1,617),(246,1,281),(255,0,32051),(259,1,1223),(275,0,167),(295,1,337),(302,1,461),(304,1,4073),(313,1,311),(324,1,2551),(333,0,251),(335,0,683),(357,1,269),(361,0,1091),(393,0,347),(407,1,109),(414,0,107),(422,0,577),(438,1,199),(440,0,977),(459,1,151),(471,0,2633),(476,0,263),(486,0,163),(512,1,211),(514,1,58991)] ++ [(535,0,139),(537,1,223),(539,1,151),(547,1,433),(552,1,25097),(561,0,193),(576,1,401),(603,1,239),(606,0,2671),(612,1,521),(614,0,233),(640,1,271),(643,1,10091),(650,0,107),(679,1,269),(700,1,419),(730,0,137),(757,0,17761),(759,0,613),(764,1,151),(777,1,101),(817,0,757),(820,0,601),(822,0,431),(831,0,107),(834,1,569),(850,1,233),(862,0,9781),(867,1,107),(868,1,367),(895,0,313),(899,1,1607),(927,0,77029),(939,0,11059),(946,0,821),(953,0,179),(961,1,719),(963,1,389),(964,0,107),(980,1,1153),(991,0,479),(1003,0,337),(1008,1,983),(1015,0,487)])
private def ps_91 : List ℕ := [3,5,7,11,13,17,19,23,29,31,83]
private def ent_91 : Bool := checkEntryFast primeTree 6 2533 91 ps_91 (1,2515) [(0,(1,0),(1,2515)),(1,(1,16),(1,2379)),(8,(1,6),(1,2448)),(37,(1,286),(1,1662)),(48,(1,37),(1,2293)),(60,(1,462),(1,1370)),(139,(1,606),(1,1150)),(146,(1,143),(1,1964)),(163,(1,561),(1,1206)),(164,(1,132),(1,1992)),(170,(1,403),(1,1469)),(197,(1,524),(1,1282)),(217,(1,965),(1,763)),(230,(1,810),(1,912)),(273,(1,182),(1,1887)),(287,(1,1687),(1,279)),(293,(1,498),(1,1316)),(300,(1,350),(1,1551)),(370,(1,661),(1,1090)),(389,(1,440),(1,1397)),(448,(1,61),(1,2176)),(466,(1,592),(1,1172)),(471,(1,1980),(1,138)),(497,(1,1301),(1,510)),(499,(1,1901),(1,174)),(511,(1,2460),(1,4)),(512,(1,2),(1,2489)),(523,(1,501),(1,1310)),(552,(1,85),(1,2113)),(561,(1,405),(1,1468)),(612,(1,266),(1,1704)),(623,(1,2015),(1,118)),(644,(1,78),(1,2131)),(721,(1,699),(1,1040)),(726,(1,1142),(1,617)),(752,(1,471),(1,1356)),(757,(1,1832),(1,202)),(817,(1,666),(1,1088)),(824,(1,481),(1,1334)),(860,(1,987),(1,743)),(872,(1,433),(1,1410)),(890,(1,1549),(1,351)),(997,(1,1663),(1,285)),(1006,(1,2006),(1,126)),(1020,(1,1943),(1,155))] ([(3,1,331),(4,1,3413),(10,1,379),(13,0,263),(15,1,347),(20,1,257),(22,0,127),(29,1,421),(44,1,467),(62,1,1087),(74,1,613),(79,1,263),(81,0,131),(83,0,683),(96,1,1091),(126,1,109),(130,1,1409),(137,1,7393),(144,1,8849),(184,0,353),(189,0,373),(191,0,15731),(194,1,839),(206,1,1609),(215,1,157),(227,0,191),(246,1,503),(275,1,859),(295,1,337),(302,1,2081),(313,1,311),(366,0,103),(368,1,10667),(407,1,109),(429,0,953),(431,0,1877),(438,0,233),(445,1,107),(484,0,811),(488,1,109),(509,0,349),(514,1,101),(528,1,1259),(535,0,1063),(539,1,151),(548,1,9479),(573,0,1933),(575,0,881),(576,1,70753),(583,1,1031)] ++ [(588,1,1201),(590,0,1103),(606,1,191),(614,0,233),(618,1,149),(648,1,45613),(660,1,461),(679,1,269),(688,1,419),(690,1,3637),(700,0,181),(702,0,13159),(705,1,619),(717,1,193),(730,0,137),(745,1,101),(759,0,95923),(773,1,229),(775,1,467),(777,1,101),(786,1,3727),(798,0,367),(826,1,107),(832,1,1453),(843,1,113),(855,1,131),(867,1,107),(881,1,419),(895,0,6101),(899,0,1327),(939,0,10427),(942,0,1049),(966,1,397),(970,1,103),(980,0,1213),(989,0,26953),(991,0,28643),(1003,0,107),(1015,0,135623),(1022,0,20219)])
private def ps_92 : List ℕ := [3,5,7,11,13,17,19,23,29,31,863]
private def ent_92 : Bool := checkEntryFast primeTree 6 2533 92 ps_92 (0,0) [(8,(1,6),(1,2503)),(13,(1,586),(1,1615)),(20,(1,46),(1,2405)),(39,(1,1155),(1,1014)),(43,(1,1117),(1,1076)),(44,(1,183),(1,2169)),(48,(1,37),(1,2436)),(60,(1,462),(1,1784)),(84,(1,149),(1,2211)),(96,(1,29),(1,2452)),(126,(1,1514),(1,678)),(130,(1,38),(1,2430)),(136,(0,0),(1,2442)),(144,(1,26),(1,2454)),(146,(1,143),(1,2222)),(163,(1,956),(1,1206)),(164,(1,132),(1,2238)),(166,(1,427),(1,1818)),(230,(1,810),(1,1374)),(333,(1,1432),(1,769)),(335,(1,1999),(1,312)),(389,(1,791),(1,1397)),(431,(1,2285),(1,112)),(466,(1,592),(1,1610)),(488,(1,538),(1,1682)),(497,(1,1725),(1,510)),(512,(1,2),(1,2526)),(514,(1,22),(1,2461)),(521,(1,372),(1,1911)),(528,(1,18),(1,2477)),(548,(1,93),(1,2320)),(573,(1,1922),(1,362)),(575,(1,2306),(1,101)),(609,(1,669),(1,1523)),(640,(0,0),(1,2488)),(644,(1,78),(1,2345)),(662,(1,667),(1,1525)),(677,(1,1271),(1,906)),(719,(1,2220),(1,146)),(759,(1,2414),(1,44)),(848,(1,160),(1,2197)),(850,(1,489),(1,1748)),(868,(1,468),(1,1778)),(937,(1,1591),(1,611)),(939,(1,2106),(1,231)),(940,(1,931),(1,1239))] ([(3,1,331),(4,1,6942967),(15,1,347),(62,1,233),(67,0,127),(72,1,195761),(79,1,263),(81,0,263),(128,1,1093),(151,1,823),(184,0,353),(191,0,2539),(194,1,103),(206,0,179),(215,1,157),(217,0,1933),(227,0,157),(255,0,192799),(275,1,859),(293,0,127),(295,1,337),(300,1,991),(313,1,311),(324,1,563),(326,0,131),(357,1,269),(366,0,103),(368,1,199),(370,1,5557),(391,0,9319),(400,1,29221),(414,0,107),(422,0,577),(429,0,3167),(445,1,107),(448,1,719),(464,1,1051),(471,0,113),(476,0,263),(484,0,811),(486,0,163),(499,0,251),(504,0,2689),(509,0,1373),(537,0,541),(539,1,151),(552,1,661),(590,0,1103),(603,1,239),(612,1,45691)] ++ [(623,0,211),(637,0,108179),(643,0,641),(648,1,6263),(660,1,4957),(684,1,4273),(693,0,683),(702,1,223),(717,1,193),(726,1,487),(745,1,101),(747,0,349),(757,0,311),(764,1,103),(773,1,229),(777,1,101),(779,0,109),(780,1,313),(798,0,367),(806,1,1319),(822,1,211),(826,0,883),(831,0,1279),(832,1,317),(843,1,113),(862,1,101),(867,1,107),(895,0,12253),(899,1,1607),(900,0,137),(920,1,2803),(927,0,241),(933,0,163),(946,0,821),(961,0,101),(963,1,389),(964,0,107),(970,1,449),(989,0,13831),(991,0,7027),(997,0,2557),(1003,0,101),(1010,1,167),(1015,0,30497),(1022,0,20219)])
private def ps_93 : List ℕ := [3,5,7,11,13,17,19,23,29,31,89]
private def ent_93 : Bool := checkEntryFast primeTree 6 2533 93 ps_93 (1,2516) [(0,(1,0),(1,2516)),(1,(1,17),(1,2379)),(43,(1,693),(1,1076)),(60,(1,462),(1,1380)),(62,(1,1017),(1,736)),(72,(1,35),(1,2310)),(101,(1,585),(1,1187)),(117,(1,1122),(1,647)),(128,(1,3),(1,2472)),(161,(1,215),(1,1823)),(164,(1,132),(1,2000)),(204,(1,366),(1,1526)),(227,(1,1018),(1,735)),(293,(1,508),(1,1316)),(333,(1,974),(1,769)),(361,(1,883),(1,865)),(375,(1,2042),(1,116)),(380,(1,1237),(1,557)),(448,(1,61),(1,2190)),(453,(1,849),(1,894)),(488,(1,538),(1,1262)),(528,(1,18),(1,2374)),(573,(1,1533),(1,362)),(576,(1,14),(1,2399)),(623,(1,2023),(1,118)),(641,(1,128),(1,2013)),(648,(1,68),(1,2162)),(666,(1,630),(1,1138)),(693,(1,1404),(1,450)),(747,(1,1890),(1,184)),(757,(1,1846),(1,202)),(768,(1,9),(1,2432)),(780,(1,238),(1,1777)),(831,(1,2271),(1,42)),(848,(1,160),(1,1937)),(890,(1,1549),(1,358)),(927,(1,2224),(1,50)),(933,(1,1202),(1,571)),(937,(1,1158),(1,611)),(940,(1,931),(1,797)),(953,(1,1701),(1,274)),(966,(1,939),(1,795)),(970,(1,901),(1,841)),(989,(1,2140),(1,77)),(997,(1,1680),(1,285)),(1003,(1,2136),(1,80))] ([(3,1,331),(4,1,127),(8,1,1213),(10,1,1117),(15,1,347),(22,0,127),(48,1,149),(55,1,139),(74,1,229),(95,1,173),(96,1,367),(133,1,107),(135,0,661),(136,1,467),(166,1,523),(184,0,353),(189,0,1063),(191,0,2953),(194,1,179),(197,0,373),(203,0,103),(206,0,179),(232,1,16433),(295,1,337),(299,1,883),(300,1,439),(302,1,211),(304,1,22469),(306,0,103),(326,0,131),(335,0,353),(377,1,241),(407,1,109),(414,0,107),(419,1,227),(422,0,577),(438,0,233),(440,0,977),(445,1,107),(466,1,163),(486,1,461),(495,0,919),(504,1,107),(509,0,157),(537,1,223),(539,1,151),(547,1,433),(548,1,2539),(561,0,389),(583,1,1031)] ++ [(606,0,2671),(614,0,233),(634,0,131),(639,0,84047),(643,1,10091),(650,0,107),(671,0,239),(672,1,82633),(679,1,269),(688,1,137),(705,1,619),(745,1,101),(750,0,251),(752,1,307),(764,0,1093),(766,0,51137),(777,1,101),(817,0,131),(820,0,601),(824,1,347),(841,0,643),(843,1,113),(844,1,653),(846,1,1217),(855,1,131),(862,0,9781),(867,1,107),(895,0,468869),(899,1,1607),(900,0,137),(920,1,929),(942,0,1049),(963,1,389),(964,0,107),(1008,1,191),(1015,0,20047)])
private def ps_94 : List ℕ := [3,5,7,11,13,17,19,23,29,31,101]
private def ent_94 : Bool := checkEntryFast primeTree 6 2533 94 ps_94 (0,167) [(20,(1,46),(1,2257)),(39,(1,754),(1,1014)),(43,(1,718),(1,1076)),(44,(1,183),(1,1915)),(59,(1,1268),(1,551)),(74,(1,168),(1,1944)),(84,(1,149),(1,1979)),(107,(1,1191),(1,603)),(117,(1,1145),(1,647)),(128,(1,3),(1,2478)),(136,(0,0),(1,2330)),(156,(1,410),(1,1491)),(170,(1,403),(1,1500)),(175,(1,1781),(1,247)),(194,(1,120),(1,2038)),(204,(1,366),(1,1553)),(227,(1,1047),(1,735)),(232,(1,317),(1,1643)),(246,(1,1381),(1,475)),(324,(1,97),(1,2101)),(361,(1,903),(1,865)),(400,(1,75),(1,2159)),(411,(1,1552),(1,367)),(429,(1,1516),(1,388)),(453,(1,872),(1,894)),(499,(1,1933),(1,174)),(514,(1,22),(1,2357)),(535,(1,1085),(1,710)),(548,(1,93),(1,2108)),(588,(1,293),(1,1689)),(609,(1,382),(1,1523)),(640,(0,0),(1,2416)),(726,(1,1142),(1,648)),(832,(1,43),(1,2279)),(834,(1,197),(1,1875)),(841,(1,688),(1,1099)),(860,(1,987),(1,777)),(872,(1,433),(1,1451)),(916,(1,459),(1,1414)),(933,(1,1229),(1,571)),(937,(1,1184),(1,611)),(940,(1,931),(1,826)),(970,(1,901),(1,867)),(986,(1,1476),(1,415)),(991,(1,2418),(1,12)),(1008,(1,764),(1,1002)),(1020,(1,1943),(1,170))] ([(0,1,167),(3,1,331),(8,1,271),(10,1,199),(22,0,127),(48,1,5647),(57,0,199),(67,0,127),(72,1,19559),(93,1,751),(95,1,173),(101,0,307),(130,1,30757),(133,1,107),(135,0,151),(139,0,157),(146,1,1867),(151,1,823),(164,1,4793),(215,1,157),(217,0,829),(230,1,1471),(243,0,7333),(255,0,217499),(288,1,107),(300,1,1091),(306,0,103),(309,1,331),(313,1,311),(366,0,103),(377,1,241),(380,1,353),(393,0,191),(419,1,227),(422,0,577),(442,0,1061),(459,1,151),(464,1,331),(466,1,1531),(484,0,811),(495,0,1171),(509,0,10559),(511,0,929),(512,1,114143),(533,0,179),(547,0,373),(552,1,10903),(561,0,113),(576,1,85259),(581,0,503)] ++ [(583,1,1031),(590,0,1103),(637,0,2917),(639,0,2441),(643,0,283),(648,1,241),(650,0,107),(660,1,1303),(662,1,2473),(666,1,977),(688,1,193),(693,0,787),(700,0,181),(702,0,13159),(730,1,271),(745,1,101),(747,0,227),(750,0,251),(764,1,107),(766,0,51137),(773,1,229),(775,0,1223),(777,1,101),(786,1,3019),(798,0,367),(806,1,107),(808,0,101),(826,0,883),(846,1,641),(855,1,131),(867,1,107),(868,1,631),(874,1,127),(884,1,347),(895,0,233),(899,0,307),(906,1,337),(953,0,151),(958,0,457),(963,1,389),(992,0,379),(1022,0,20219)])
private def ps_95 : List ℕ := [3,5,7,11,13,17,19,23,29,37,449]
private def ent_95 : Bool := checkEntryFast primeTree 6 2533 95 ps_95 (1,2530) [(0,(1,0),(1,2530)),(13,(1,503),(1,1642)),(44,(1,183),(1,2122)),(48,(1,37),(1,2409)),(53,(1,928),(1,1149)),(72,(1,35),(1,2415)),(81,(1,380),(1,1812)),(93,(1,1494),(1,629)),(96,(1,29),(1,2429)),(107,(1,1510),(1,603)),(121,(1,1394),(1,721)),(142,(1,491),(1,1655)),(186,(1,876),(1,1211)),(234,(1,801),(1,1294)),(257,(1,105),(1,2244)),(282,(1,386),(1,1809)),(304,(1,89),(1,2287)),(330,(1,347),(1,1867)),(337,(1,638),(1,1478)),(375,(1,2229),(1,116)),(380,(1,1237),(1,860)),(402,(1,314),(1,1929)),(442,(1,1248),(1,846)),(445,(1,2165),(1,150)),(448,(1,61),(1,2344)),(469,(1,1697),(1,463)),(499,(1,2135),(1,174)),(511,(1,2502),(1,4)),(517,(1,333),(1,1899)),(548,(1,93),(1,2276)),(575,(1,2251),(1,101)),(576,(1,14),(1,2474)),(625,(1,1095),(1,983)),(639,(1,2427),(1,30)),(641,(1,243),(1,2033)),(721,(1,996),(1,1086)),(779,(1,1157),(1,921)),(793,(1,1022),(1,1058)),(822,(1,1140),(1,934)),(860,(1,987),(1,1093)),(868,(1,468),(1,1692)),(872,(1,433),(1,1737)),(942,(1,1627),(1,522)),(961,(1,817),(1,1279)),(973,(1,1987),(1,277)),(1013,(1,2272),(1,95)),(1020,(1,1943),(1,306))] (([(3,0,149),(4,1,367),(8,1,129529),(15,1,347),(20,1,269),(46,1,6701),(60,1,7873),(83,0,197),(84,1,101),(110,1,277),(114,1,11987),(117,1,1301),(128,1,51971),(139,0,523),(146,1,23251),(151,1,823),(153,0,439),(156,1,193),(184,0,353),(191,0,3607),(204,1,587),(225,0,821),(227,0,1949),(230,0,241),(290,1,229),(295,1,337),(300,1,443),(309,0,131),(324,1,109913),(326,0,401),(335,0,7559),(354,1,4217),(368,1,193),(391,0,7309),(400,1,34337),(407,1,109),(417,1,1193),(426,1,6971),(431,0,421),(438,1,911),(440,0,977),(453,1,2521),(462,1,463),(464,1,233),(471,0,7829),(476,0,263),(504,0,2689),(512,1,563),(523,0,103),(528,1,137)] ++ [(537,1,4273),(539,1,151),(542,0,347),(552,1,197),(570,1,181),(585,0,307),(588,1,211),(603,1,239),(609,0,137),(612,1,43271),(634,0,167),(643,1,10091),(644,1,661),(660,1,257),(674,1,16217),(681,1,2111),(688,1,863),(693,0,6089),(710,0,103),(719,0,25639),(747,0,347),(754,1,1657),(759,0,277),(764,1,107),(766,0,389),(770,1,359),(775,1,467),(780,1,1117),(786,1,109),(820,0,601),(824,1,787),(832,1,2687),(843,1,113),(848,1,127),(855,1,131),(865,0,167),(867,1,107),(870,0,3863),(890,1,317),(895,0,3433),(897,1,587),(899,1,1607),(900,0,137),(902,1,2039),(909,1,349),(939,0,1999),(958,0,251),(963,1,389),(964,0,107),(966,0,353)]) ++ [(1001,0,173),(1008,1,1709)])
private def ps_96 : List ℕ := [3,5,7,11,13,17,19,23,29,31,271]
private def ent_96 : Bool := checkEntryFast primeTree 6 2533 96 ps_96 (0,197) [(8,(1,6),(1,2483)),(73,(1,353),(1,1757)),(84,(1,149),(1,2096)),(91,(1,1413),(1,583)),(96,(1,29),(1,2390)),(113,(1,701),(1,1277)),(126,(1,1514),(1,513)),(144,(1,26),(1,2393)),(164,(1,132),(1,2126)),(194,(1,120),(1,2150)),(230,(1,810),(1,1147)),(300,(1,350),(1,1758)),(304,(1,89),(1,2210)),(365,(1,1727),(1,368)),(380,(1,1237),(1,739)),(383,(1,2408),(1,23)),(403,(1,1144),(1,812)),(512,(1,2),(1,2510)),(515,(1,290),(1,1856)),(525,(1,658),(1,1321)),(541,(1,1204),(1,760)),(549,(1,613),(1,1376)),(551,(1,1246),(1,732)),(567,(1,1782),(1,337)),(588,(1,293),(1,1850)),(589,(1,1135),(1,824)),(617,(1,1024),(1,916)),(648,(1,68),(1,2275)),(660,(1,259),(1,1916)),(672,(1,59),(1,2308)),(690,(1,576),(1,1421)),(737,(1,890),(1,1074)),(768,(1,9),(1,2469)),(786,(1,227),(1,1969)),(806,(1,573),(1,1427)),(834,(1,197),(1,2019)),(844,(1,505),(1,1518)),(863,(1,2338),(1,47)),(868,(1,468),(1,1575)),(874,(1,977),(1,954)),(885,(1,1955),(1,239)),(943,(1,2323),(1,52)),(947,(1,1939),(1,249)),(981,(1,1885),(1,278)),(1008,(1,764),(1,1200)),(1011,(1,2225),(1,86)),(1023,(1,2518),(1,1))] ([(0,1,197),(4,1,751),(7,0,293),(10,1,59453),(11,0,383),(20,1,2141),(44,1,199),(45,0,443),(49,1,643),(99,0,283),(114,1,257),(127,0,257),(130,1,997),(131,1,1669),(136,1,6907),(145,1,269),(146,1,137),(157,1,613),(159,0,41761),(170,1,8543),(184,0,353),(206,0,179),(231,0,1013),(232,1,3469),(235,1,251),(263,1,239),(281,0,331),(288,1,10613),(289,1,4657),(302,1,701),(306,0,103),(329,0,113),(371,1,103),(400,1,179),(421,1,919),(438,0,233),(439,0,131),(449,0,151),(451,0,617),(464,1,239),(466,1,1223),(485,1,197),(486,0,163),(488,1,127),(514,1,2262437),(543,0,32069),(548,1,113),(552,1,23629),(555,0,263),(590,0,1103)] ++ [(593,1,113),(631,0,77201),(634,0,131),(640,1,2129),(651,1,1033),(662,1,2579),(673,0,659),(688,1,21683),(691,0,229),(700,0,181),(708,0,113),(726,1,101),(729,1,229),(750,0,251),(766,0,51137),(767,0,151),(797,1,139),(798,1,1181),(809,0,151),(847,0,2281),(862,0,9781),(871,0,367),(906,1,7253),(918,0,193),(942,1,223),(958,0,457),(959,0,3593),(969,1,379),(980,0,1213),(983,0,6011),(985,1,107),(992,0,379),(1010,0,199),(1022,0,20219)])
private def ps_97 : List ℕ := [3,5,7,11,13,17,19,23,31,37,271]
private def ent_97 : Bool := checkEntryFast primeTree 6 2533 97 ps_97 (1,2528) [(0,(1,0),(1,2528)),(8,(1,6),(1,2487)),(35,(1,429),(1,1662)),(93,(1,1413),(1,629)),(96,(1,29),(1,2404)),(113,(1,701),(1,1324)),(116,(1,400),(1,1713)),(118,(1,949),(1,1032)),(145,(1,320),(1,1848)),(185,(1,1259),(1,757)),(191,(1,2291),(1,72)),(304,(1,89),(1,2235)),(335,(1,1857),(1,312)),(370,(1,694),(1,1333)),(374,(1,1343),(1,685)),(375,(1,2193),(1,116)),(387,(1,637),(1,1397)),(441,(1,1619),(1,467)),(446,(1,1858),(1,311)),(468,(1,592),(1,1457)),(511,(1,2495),(1,4)),(512,(1,2),(1,2512)),(513,(1,71),(1,2292)),(516,(1,22),(1,2423)),(517,(1,290),(1,1899)),(531,(1,668),(1,1360)),(552,(1,85),(1,2249)),(575,(1,2206),(1,101)),(576,(1,14),(1,2459)),(582,(1,344),(1,1801)),(617,(1,1024),(1,958)),(648,(1,68),(1,2300)),(654,(1,745),(1,1278)),(671,(1,2166),(1,124)),(737,(1,890),(1,1118)),(824,(1,481),(1,1595)),(831,(1,2367),(1,42)),(832,(1,43),(1,2364)),(836,(1,197),(1,2046)),(876,(1,977),(1,1003)),(890,(1,1581),(1,494)),(908,(1,493),(1,1585)),(921,(1,1402),(1,633)),(972,(1,901),(1,1101)),(974,(1,1592),(1,483)),(1008,(1,764),(1,1252)),(1010,(1,1460),(1,588)),(1013,(1,2225),(1,95))] ([(11,0,379),(12,1,173),(13,0,383),(15,1,347),(30,0,503),(48,1,31517),(49,1,1031),(55,1,139),(72,1,184111),(73,1,227),(76,1,139),(78,1,151),(117,1,1301),(128,1,146639),(132,1,563),(136,1,1657),(146,1,151),(148,1,9173),(151,1,823),(172,1,293),(196,1,167),(214,1,103),(215,1,157),(232,1,12379),(234,1,401),(255,0,5573),(269,0,1423),(282,1,6823),(288,1,101),(290,1,91381),(291,0,131),(295,1,337),(309,0,887),(334,0,439),(354,1,2083),(355,1,269),(358,0,1483),(369,1,743),(400,1,4139),(402,1,1429),(407,1,109),(427,0,101),(440,0,977),(444,0,1061),(449,0,151),(453,1,2521),(464,1,727),(470,1,1471),(471,0,107),(504,0,2689)] ++ [(528,1,139),(533,0,103),(535,0,313),(557,0,263),(570,1,983),(583,1,1031),(622,1,311),(635,0,2557),(639,0,191),(640,1,124529),(652,0,107),(653,1,251),(674,1,9209),(675,0,2857),(691,0,257),(693,0,229),(694,1,127),(715,1,193),(719,0,1399),(729,0,2113),(740,1,103),(758,0,10627),(786,1,911),(814,1,1669),(825,0,1367),(828,0,883),(833,1,8581),(848,1,6961),(850,1,8287),(855,1,131),(872,1,367),(929,0,499),(931,0,607),(969,1,1373),(987,0,47093),(1014,1,149),(1015,0,76367)])
private def ps_98 : List ℕ := [3,5,7,11,13,17,19,23,29,31,97]
private def ent_98 : Bool := checkEntryFast primeTree 6 2533 98 ps_98 (0,193) [(9,(1,88),(1,2118)),(33,(1,79),(1,2145)),(44,(1,183),(1,1907)),(48,(1,37),(1,2311)),(60,(1,462),(1,1398)),(74,(1,168),(1,1940)),(85,(1,621),(1,1170)),(114,(1,400),(1,1496)),(126,(1,1514),(1,384)),(127,(1,2178),(1,65)),(128,(1,3),(1,2476)),(146,(1,143),(1,1988)),(156,(1,410),(1,1479)),(166,(1,427),(1,1455)),(167,(1,1194),(1,593)),(170,(1,403),(1,1492)),(183,(1,1743),(1,263)),(209,(1,484),(1,1363)),(211,(1,1070),(1,714)),(223,(1,2138),(1,84)),(231,(1,1672),(1,303)),(302,(1,839),(1,918)),(324,(1,97),(1,2092)),(331,(1,1005),(1,755)),(365,(1,1541),(1,368)),(367,(1,2071),(1,104)),(400,(1,75),(1,2155)),(403,(1,933),(1,812)),(512,(1,2),(1,2493)),(514,(1,22),(1,2353)),(515,(1,203),(1,1856)),(525,(1,518),(1,1321)),(527,(1,1108),(1,674)),(543,(1,1650),(1,310)),(660,(1,259),(1,1747)),(667,(1,1489),(1,406)),(768,(1,9),(1,2439)),(806,(1,573),(1,1219)),(832,(1,43),(1,2273)),(850,(1,489),(1,1359)),(871,(1,1864),(1,198)),(916,(1,459),(1,1405)),(943,(1,2221),(1,52)),(947,(1,1774),(1,249)),(966,(1,939),(1,808)),(986,(1,1476),(1,412)),(995,(1,1702),(1,282)),(1006,(1,2006),(1,133)),(1020,(1,1943),(1,165))] ([(0,1,193),(4,1,109),(7,1,317),(8,1,1367),(10,1,661),(11,1,16007),(22,0,127),(45,0,127),(49,0,223),(62,1,521),(72,1,298201),(75,1,2671),(87,0,599),(96,1,79817),(109,0,1399),(111,0,14879),(141,1,113),(143,1,593),(195,0,233),(204,1,5791),(206,0,179),(235,1,251),(246,1,257),(261,1,20341),(279,1,601),(281,1,4591),(283,0,1373),(288,1,15551),(289,1,4657),(345,1,479),(347,0,181),(353,1,157),(366,0,103),(368,1,16903),(371,1,103),(385,1,277),(387,0,311),(427,0,2281),(438,1,227),(442,1,107),(443,0,331),(485,1,197),(486,0,163),(501,0,293),(503,0,317),(528,1,223),(541,0,101),(577,1,743),(579,0,331),(612,1,229)] ++ [(614,0,233),(619,1,277),(630,0,467),(631,0,887),(634,1,109),(635,0,37483),(644,1,173),(651,1,1033),(662,1,157),(672,1,257),(684,1,433),(701,0,509),(702,0,13159),(703,0,313),(708,0,113),(730,0,137),(731,0,223),(738,1,2659),(765,0,3919),(769,1,163),(771,1,5483),(787,1,1973),(805,1,307),(807,1,211),(808,0,101),(809,0,619),(827,1,149),(834,1,251),(844,1,109),(846,1,157),(872,1,1693),(884,0,103),(907,1,109),(941,0,1697),(959,0,103),(969,1,379),(980,0,1213),(992,0,379),(1023,0,461)])
private def ps_99 : List ℕ := [3,5,7,11,13,17,19,23,29,37,1451]
private def ent_99 : Bool := checkEntryFast primeTree 6 2533 99 ps_99 (1,2532) [(0,(1,0),(1,2532)),(1,(1,74),(1,2389)),(19,(1,682),(1,1637)),(29,(1,1221),(1,1096)),(34,(1,48),(1,2438)),(60,(1,462),(1,1897)),(72,(1,35),(1,2463)),(93,(1,1691),(1,629)),(105,(1,1039),(1,1273)),(110,(1,976),(1,1332)),(114,(1,419),(1,1949)),(128,(1,3),(1,2524)),(139,(1,1165),(1,1150)),(146,(1,156),(1,2281)),(175,(1,2157),(1,247)),(186,(1,876),(1,1454)),(217,(1,1522),(1,790)),(232,(1,317),(1,2072)),(269,(1,1020),(1,1292)),(321,(1,401),(1,1968)),(324,(1,97),(1,2358)),(337,(1,842),(1,1478)),(368,(1,257),(1,2146)),(380,(1,1237),(1,1087)),(391,(1,1573),(1,744)),(400,(1,75),(1,2388)),(426,(1,696),(1,1620)),(495,(1,2466),(1,34)),(499,(1,2247),(1,174)),(585,(1,809),(1,1503)),(609,(1,762),(1,1557)),(612,(1,266),(1,2137)),(625,(1,1323),(1,983)),(640,(0,0),(1,2499)),(644,(1,78),(1,2384)),(660,(1,259),(1,2142)),(671,(1,2326),(1,124)),(750,(1,1736),(1,587)),(759,(1,2447),(1,44)),(768,(1,9),(1,2508)),(770,(1,69),(1,2395)),(777,(1,707),(1,1613)),(810,(1,566),(1,1760)),(872,(1,433),(1,1927)),(920,(1,428),(1,1936)),(927,(1,2433),(1,50)),(942,(1,1627),(1,692)),(991,(1,2501),(1,12)),(1003,(1,2381),(1,80))] ([(4,1,1507139),(8,1,149),(20,1,2297),(46,1,1381),(55,1,139),(59,0,21491),(83,0,1597),(86,1,5839),(117,1,1301),(136,1,139),(137,1,1087),(156,1,2333),(164,1,4441),(215,1,157),(230,0,241),(241,1,1873),(243,0,1051),(250,1,101),(273,1,32719),(275,0,137),(288,1,363901),(299,1,883),(300,1,293),(326,0,401),(330,1,103),(335,0,27737),(370,1,3331),(377,0,1733),(417,0,701),(419,1,227),(429,0,683),(448,1,367),(457,1,2549),(459,1,151),(469,0,137),(476,0,263),(478,0,757),(484,0,811),(497,0,151),(504,0,2689),(512,1,929),(533,1,1409),(537,1,4273),(554,1,45131),(557,0,5479),(575,0,149),(583,1,1031),(588,1,491),(623,0,24781),(641,0,193)] ++ [(674,1,349),(679,1,269),(681,1,2111),(684,1,827),(710,0,103),(719,0,103),(766,0,389),(775,1,467),(779,0,359),(793,0,173),(806,1,10337),(808,0,101),(817,1,127),(820,0,601),(831,0,773),(832,1,61231),(844,1,263),(855,1,131),(857,1,173),(865,0,139),(867,1,107),(874,0,1433),(884,0,103),(886,1,163),(902,1,809),(906,0,137),(918,1,191),(939,0,4091),(963,1,389),(973,0,1279),(992,0,379),(1001,0,191),(1010,1,269),(1015,0,6883)])
private def ps_100 : List ℕ := [3,5,7,11,13,17,19,23,29,31,229]
private def ent_100 : Bool := checkEntryFast primeTree 6 2533 100 ps_100 (0,233) [(4,(1,7),(1,2471)),(10,(1,51),(1,2316)),(60,(1,462),(1,1554)),(71,(1,855),(1,1083)),(73,(1,335),(1,1757)),(96,(1,29),(1,2380)),(126,(1,1514),(1,485)),(136,(0,0),(1,2371)),(156,(1,410),(1,1628)),(183,(1,1879),(1,263)),(211,(1,1231),(1,714)),(232,(1,317),(1,1786)),(277,(1,657),(1,1295)),(302,(1,839),(1,1094)),(370,(1,661),(1,1290)),(380,(1,1237),(1,708)),(400,(1,75),(1,2237)),(437,(1,1629),(1,408)),(501,(1,2029),(1,179)),(515,(1,276),(1,1856)),(541,(1,1180),(1,760)),(543,(1,1797),(1,310)),(551,(1,1207),(1,732)),(555,(1,1169),(1,770)),(567,(1,1752),(1,337)),(576,(1,14),(1,2445)),(635,(1,2084),(1,145)),(648,(1,68),(1,2254)),(666,(1,630),(1,1326)),(667,(1,1638),(1,406)),(684,(1,601),(1,1362)),(688,(1,218),(1,1965)),(690,(1,576),(1,1382)),(726,(1,1142),(1,786)),(737,(1,863),(1,1074)),(767,(1,2481),(1,5)),(786,(1,227),(1,1945)),(809,(1,881),(1,1035)),(844,(1,505),(1,1498)),(860,(1,987),(1,919)),(871,(1,1995),(1,198)),(941,(1,1931),(1,234)),(943,(1,2312),(1,52)),(959,(1,2464),(1,10)),(970,(1,901),(1,1010)),(983,(1,2264),(1,67)),(995,(1,1847),(1,282)),(1006,(1,2006),(1,192)),(1008,(1,764),(1,1175))] ([(0,1,233),(7,1,317),(8,1,182201),(20,1,2909),(21,1,281),(22,0,127),(23,1,3209),(25,0,233),(44,1,12161),(45,0,569),(72,1,271),(75,1,2671),(91,0,467),(111,0,571),(113,0,149),(114,1,569),(129,1,199),(130,1,293),(141,1,113),(144,1,268777),(145,1,269),(146,1,211),(164,1,347),(166,1,7127),(169,0,421),(206,0,179),(223,0,58391),(230,1,1663),(249,0,7013),(251,0,2663),(279,1,601),(283,0,227),(288,1,227),(289,1,4657),(306,0,103),(324,1,283),(326,0,131),(347,0,887),(353,1,157),(355,1,163),(365,0,137),(366,0,103),(367,0,1153),(368,1,14621),(385,1,277),(387,0,467),(421,1,919),(423,1,131),(438,0,233),(442,0,1061)] ++ [(448,1,971),(486,0,163),(525,0,353),(548,1,331),(579,0,113),(589,0,257),(606,1,193),(612,1,937),(617,0,1439),(618,1,3347),(631,0,10093),(644,1,1597),(650,0,107),(651,1,1033),(665,1,101),(672,1,80929),(673,1,131),(689,0,211),(701,0,139),(703,0,191),(708,0,113),(764,0,1093),(766,0,51137),(768,1,630823),(780,1,19543),(787,0,647),(797,1,139),(807,1,211),(827,1,149),(846,0,223),(847,0,409),(848,1,2557),(862,0,9781),(890,1,163),(900,0,137),(907,1,109),(920,1,1487),(942,1,463),(947,0,4211),(958,0,457),(964,0,107),(966,1,359),(969,1,379),(981,0,1091),(992,0,379),(1023,0,257)])
private theorem ok_egrp0 : (ent_0 && ent_2 && ent_3 && ent_4 && ent_5 && ent_6 && ent_7 && ent_8 && ent_9 && ent_10) = true := by decide +kernel
private theorem ok_egrp1 : (ent_11 && ent_12 && ent_13 && ent_14 && ent_15 && ent_16 && ent_17 && ent_18 && ent_19 && ent_20) = true := by decide +kernel
private theorem ok_egrp2 : (ent_21 && ent_22 && ent_23 && ent_24 && ent_25 && ent_26 && ent_27 && ent_28 && ent_29 && ent_30) = true := by decide +kernel
private theorem ok_egrp3 : (ent_31 && ent_32 && ent_33 && ent_34 && ent_35 && ent_36 && ent_37 && ent_38 && ent_39 && ent_40) = true := by decide +kernel
private theorem ok_egrp4 : (ent_41 && ent_42 && ent_43 && ent_44 && ent_45 && ent_46 && ent_47 && ent_48 && ent_49 && ent_50) = true := by decide +kernel
private theorem ok_egrp5 : (ent_51 && ent_52 && ent_53 && ent_54 && ent_55 && ent_56 && ent_57 && ent_58 && ent_59 && ent_60) = true := by decide +kernel
private theorem ok_egrp6 : (ent_61 && ent_62 && ent_63 && ent_64 && ent_65 && ent_66 && ent_67 && ent_68 && ent_69 && ent_70) = true := by decide +kernel
private theorem ok_egrp7 : (ent_71 && ent_72 && ent_73 && ent_74 && ent_75 && ent_76 && ent_77 && ent_78 && ent_79 && ent_80) = true := by decide +kernel
private theorem ok_egrp8 : (ent_81 && ent_82 && ent_83 && ent_84 && ent_85 && ent_86 && ent_87 && ent_88 && ent_89 && ent_90) = true := by decide +kernel
private theorem ok_egrp9 : (ent_91 && ent_92 && ent_93 && ent_94 && ent_95 && ent_96 && ent_97 && ent_98 && ent_99 && ent_100) = true := by decide +kernel

end A328416Proof

theorem OMA.solution : OMA.R_oeis_a328416_R1.H1 := by
  intro n hn
  have he0 := A328416Proof.ok_egrp0
  simp only [Bool.and_eq_true] at he0
  have he1 := A328416Proof.ok_egrp1
  simp only [Bool.and_eq_true] at he1
  have he2 := A328416Proof.ok_egrp2
  simp only [Bool.and_eq_true] at he2
  have he3 := A328416Proof.ok_egrp3
  simp only [Bool.and_eq_true] at he3
  have he4 := A328416Proof.ok_egrp4
  simp only [Bool.and_eq_true] at he4
  have he5 := A328416Proof.ok_egrp5
  simp only [Bool.and_eq_true] at he5
  have he6 := A328416Proof.ok_egrp6
  simp only [Bool.and_eq_true] at he6
  have he7 := A328416Proof.ok_egrp7
  simp only [Bool.and_eq_true] at he7
  have he8 := A328416Proof.ok_egrp8
  simp only [Bool.and_eq_true] at he8
  have he9 := A328416Proof.ok_egrp9
  simp only [Bool.and_eq_true] at he9
  match n, hn with
  | 0, _ => exact ⟨A328416Proof.ps_0.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he0.1.1.1.1.1.1.1.1.1⟩
  | 1, _ => exact ⟨4, by decide, A328416Proof.numSol_four⟩
  | 2, _ => exact ⟨A328416Proof.ps_2.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he0.1.1.1.1.1.1.1.1.2⟩
  | 3, _ => exact ⟨A328416Proof.ps_3.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he0.1.1.1.1.1.1.1.2⟩
  | 4, _ => exact ⟨A328416Proof.ps_4.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he0.1.1.1.1.1.1.2⟩
  | 5, _ => exact ⟨A328416Proof.ps_5.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he0.1.1.1.1.1.2⟩
  | 6, _ => exact ⟨A328416Proof.ps_6.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he0.1.1.1.1.2⟩
  | 7, _ => exact ⟨A328416Proof.ps_7.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he0.1.1.1.2⟩
  | 8, _ => exact ⟨A328416Proof.ps_8.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he0.1.1.2⟩
  | 9, _ => exact ⟨A328416Proof.ps_9.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he0.1.2⟩
  | 10, _ => exact ⟨A328416Proof.ps_10.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he0.2⟩
  | 11, _ => exact ⟨A328416Proof.ps_11.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he1.1.1.1.1.1.1.1.1.1⟩
  | 12, _ => exact ⟨A328416Proof.ps_12.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he1.1.1.1.1.1.1.1.1.2⟩
  | 13, _ => exact ⟨A328416Proof.ps_13.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he1.1.1.1.1.1.1.1.2⟩
  | 14, _ => exact ⟨A328416Proof.ps_14.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he1.1.1.1.1.1.1.2⟩
  | 15, _ => exact ⟨A328416Proof.ps_15.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he1.1.1.1.1.1.2⟩
  | 16, _ => exact ⟨A328416Proof.ps_16.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he1.1.1.1.1.2⟩
  | 17, _ => exact ⟨A328416Proof.ps_17.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he1.1.1.1.2⟩
  | 18, _ => exact ⟨A328416Proof.ps_18.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he1.1.1.2⟩
  | 19, _ => exact ⟨A328416Proof.ps_19.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he1.1.2⟩
  | 20, _ => exact ⟨A328416Proof.ps_20.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he1.2⟩
  | 21, _ => exact ⟨A328416Proof.ps_21.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he2.1.1.1.1.1.1.1.1.1⟩
  | 22, _ => exact ⟨A328416Proof.ps_22.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he2.1.1.1.1.1.1.1.1.2⟩
  | 23, _ => exact ⟨A328416Proof.ps_23.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he2.1.1.1.1.1.1.1.2⟩
  | 24, _ => exact ⟨A328416Proof.ps_24.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he2.1.1.1.1.1.1.2⟩
  | 25, _ => exact ⟨A328416Proof.ps_25.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he2.1.1.1.1.1.2⟩
  | 26, _ => exact ⟨A328416Proof.ps_26.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he2.1.1.1.1.2⟩
  | 27, _ => exact ⟨A328416Proof.ps_27.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he2.1.1.1.2⟩
  | 28, _ => exact ⟨A328416Proof.ps_28.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he2.1.1.2⟩
  | 29, _ => exact ⟨A328416Proof.ps_29.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he2.1.2⟩
  | 30, _ => exact ⟨A328416Proof.ps_30.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he2.2⟩
  | 31, _ => exact ⟨A328416Proof.ps_31.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he3.1.1.1.1.1.1.1.1.1⟩
  | 32, _ => exact ⟨A328416Proof.ps_32.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he3.1.1.1.1.1.1.1.1.2⟩
  | 33, _ => exact ⟨A328416Proof.ps_33.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he3.1.1.1.1.1.1.1.2⟩
  | 34, _ => exact ⟨A328416Proof.ps_34.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he3.1.1.1.1.1.1.2⟩
  | 35, _ => exact ⟨A328416Proof.ps_35.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he3.1.1.1.1.1.2⟩
  | 36, _ => exact ⟨A328416Proof.ps_36.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he3.1.1.1.1.2⟩
  | 37, _ => exact ⟨A328416Proof.ps_37.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he3.1.1.1.2⟩
  | 38, _ => exact ⟨A328416Proof.ps_38.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he3.1.1.2⟩
  | 39, _ => exact ⟨A328416Proof.ps_39.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he3.1.2⟩
  | 40, _ => exact ⟨A328416Proof.ps_40.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he3.2⟩
  | 41, _ => exact ⟨A328416Proof.ps_41.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he4.1.1.1.1.1.1.1.1.1⟩
  | 42, _ => exact ⟨A328416Proof.ps_42.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he4.1.1.1.1.1.1.1.1.2⟩
  | 43, _ => exact ⟨A328416Proof.ps_43.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he4.1.1.1.1.1.1.1.2⟩
  | 44, _ => exact ⟨A328416Proof.ps_44.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he4.1.1.1.1.1.1.2⟩
  | 45, _ => exact ⟨A328416Proof.ps_45.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he4.1.1.1.1.1.2⟩
  | 46, _ => exact ⟨A328416Proof.ps_46.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he4.1.1.1.1.2⟩
  | 47, _ => exact ⟨A328416Proof.ps_47.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he4.1.1.1.2⟩
  | 48, _ => exact ⟨A328416Proof.ps_48.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he4.1.1.2⟩
  | 49, _ => exact ⟨A328416Proof.ps_49.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he4.1.2⟩
  | 50, _ => exact ⟨A328416Proof.ps_50.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he4.2⟩
  | 51, _ => exact ⟨A328416Proof.ps_51.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he5.1.1.1.1.1.1.1.1.1⟩
  | 52, _ => exact ⟨A328416Proof.ps_52.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he5.1.1.1.1.1.1.1.1.2⟩
  | 53, _ => exact ⟨A328416Proof.ps_53.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he5.1.1.1.1.1.1.1.2⟩
  | 54, _ => exact ⟨A328416Proof.ps_54.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he5.1.1.1.1.1.1.2⟩
  | 55, _ => exact ⟨A328416Proof.ps_55.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he5.1.1.1.1.1.2⟩
  | 56, _ => exact ⟨A328416Proof.ps_56.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he5.1.1.1.1.2⟩
  | 57, _ => exact ⟨A328416Proof.ps_57.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he5.1.1.1.2⟩
  | 58, _ => exact ⟨A328416Proof.ps_58.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he5.1.1.2⟩
  | 59, _ => exact ⟨A328416Proof.ps_59.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he5.1.2⟩
  | 60, _ => exact ⟨A328416Proof.ps_60.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he5.2⟩
  | 61, _ => exact ⟨A328416Proof.ps_61.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he6.1.1.1.1.1.1.1.1.1⟩
  | 62, _ => exact ⟨A328416Proof.ps_62.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he6.1.1.1.1.1.1.1.1.2⟩
  | 63, _ => exact ⟨A328416Proof.ps_63.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he6.1.1.1.1.1.1.1.2⟩
  | 64, _ => exact ⟨A328416Proof.ps_64.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he6.1.1.1.1.1.1.2⟩
  | 65, _ => exact ⟨A328416Proof.ps_65.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he6.1.1.1.1.1.2⟩
  | 66, _ => exact ⟨A328416Proof.ps_66.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he6.1.1.1.1.2⟩
  | 67, _ => exact ⟨A328416Proof.ps_67.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he6.1.1.1.2⟩
  | 68, _ => exact ⟨A328416Proof.ps_68.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he6.1.1.2⟩
  | 69, _ => exact ⟨A328416Proof.ps_69.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he6.1.2⟩
  | 70, _ => exact ⟨A328416Proof.ps_70.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he6.2⟩
  | 71, _ => exact ⟨A328416Proof.ps_71.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he7.1.1.1.1.1.1.1.1.1⟩
  | 72, _ => exact ⟨A328416Proof.ps_72.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he7.1.1.1.1.1.1.1.1.2⟩
  | 73, _ => exact ⟨A328416Proof.ps_73.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he7.1.1.1.1.1.1.1.2⟩
  | 74, _ => exact ⟨A328416Proof.ps_74.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he7.1.1.1.1.1.1.2⟩
  | 75, _ => exact ⟨A328416Proof.ps_75.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he7.1.1.1.1.1.2⟩
  | 76, _ => exact ⟨A328416Proof.ps_76.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he7.1.1.1.1.2⟩
  | 77, _ => exact ⟨A328416Proof.ps_77.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he7.1.1.1.2⟩
  | 78, _ => exact ⟨A328416Proof.ps_78.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he7.1.1.2⟩
  | 79, _ => exact ⟨A328416Proof.ps_79.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he7.1.2⟩
  | 80, _ => exact ⟨A328416Proof.ps_80.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he7.2⟩
  | 81, _ => exact ⟨A328416Proof.ps_81.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he8.1.1.1.1.1.1.1.1.1⟩
  | 82, _ => exact ⟨A328416Proof.ps_82.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he8.1.1.1.1.1.1.1.1.2⟩
  | 83, _ => exact ⟨A328416Proof.ps_83.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he8.1.1.1.1.1.1.1.2⟩
  | 84, _ => exact ⟨A328416Proof.ps_84.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he8.1.1.1.1.1.1.2⟩
  | 85, _ => exact ⟨A328416Proof.ps_85.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he8.1.1.1.1.1.2⟩
  | 86, _ => exact ⟨A328416Proof.ps_86.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he8.1.1.1.1.2⟩
  | 87, _ => exact ⟨A328416Proof.ps_87.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he8.1.1.1.2⟩
  | 88, _ => exact ⟨A328416Proof.ps_88.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he8.1.1.2⟩
  | 89, _ => exact ⟨A328416Proof.ps_89.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he8.1.2⟩
  | 90, _ => exact ⟨A328416Proof.ps_90.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he8.2⟩
  | 91, _ => exact ⟨A328416Proof.ps_91.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he9.1.1.1.1.1.1.1.1.1⟩
  | 92, _ => exact ⟨A328416Proof.ps_92.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he9.1.1.1.1.1.1.1.1.2⟩
  | 93, _ => exact ⟨A328416Proof.ps_93.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he9.1.1.1.1.1.1.1.2⟩
  | 94, _ => exact ⟨A328416Proof.ps_94.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he9.1.1.1.1.1.1.2⟩
  | 95, _ => exact ⟨A328416Proof.ps_95.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he9.1.1.1.1.1.2⟩
  | 96, _ => exact ⟨A328416Proof.ps_96.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he9.1.1.1.1.2⟩
  | 97, _ => exact ⟨A328416Proof.ps_97.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he9.1.1.1.2⟩
  | 98, _ => exact ⟨A328416Proof.ps_98.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he9.1.1.2⟩
  | 99, _ => exact ⟨A328416Proof.ps_99.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he9.1.2⟩
  | 100, _ => exact ⟨A328416Proof.ps_100.prod, A328416Proof.checkEntryFast_sound A328416Proof.primeTree_prime he9.2⟩
  | n + 101, hn => omega
