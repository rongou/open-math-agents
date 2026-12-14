import OMAReductions.R_Erdos366_erdos_366_R1_H1_R1
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.LucasPrimality

/-!
# A single pass through the primes for Erdős 366

Author: Ethan
Credit: @Ethant35

Start at a seed exponent s and scan the primes in increasing order. At p,
multiply the current exponent by p exactly when p divides the predecessor
just once. Such a step is forced for every successful multiple of s.
It fixes p permanently and cannot introduce any smaller prime divisor.
The local test in H2 only uses powers with exponents at most p - 1.
At each step it uses the current exponent only modulo p and p - 1
to determine whether to multiply.

Consequently the scan is bounded if and only if there is a successful
multiple of the seed. The eventual exponent divides every such multiple.
The remaining question is boundedness for some primitive base and seed
making the upper endpoint cubefull. The seed can be restricted to one,
four or a prime. For base two we certify the cutoff 1231 in the kernel. The radical of
any even successful exponent for this base must exceed 2^4096.

The converse direction uses the integral-point parametrization from
the parent reduction. No uniform bound or witness is assumed.
-/

namespace OMA.R_Erdos366_erdos_366_R1_H1_R1_H1_R1

open UniqueFactorizationMonoid

/-- A bounded scan produces a least exponent in divisibility order. -/
def H1 : Prop :=
  ∀ (x s : ℕ) (f : ℕ → ℕ), 1 < x → 0 < s → f 0 = s →
    (∀ p, f (p + 1) =
      if p.Prime ∧ p ∣ x ^ f p - 1 ∧ ¬ p ^ 2 ∣ x ^ f p - 1 then f p * p else f p) →
    (∃ B, ∀ i, f i ≤ B) →
    ∃ j, 0 < f j ∧ s ∣ f j ∧ (2 : ℕ).Full (x ^ f j - 1) ∧
      (∀ i, j ≤ i → f i = f j) ∧
      ∀ m : ℕ, 0 < m → s ∣ m → (2 : ℕ).Full (x ^ m - 1) →
        f j ∣ s.lcm (radical m)

/-- The search concerns deterministic sequences, with no unknown endpoint. -/
def H2 : Prop :=
  ∃ (x s : ℕ) (f : ℕ → ℕ), 1 < x ∧ (∀ b e : ℕ, 2 ≤ e → x ≠ b ^ e) ∧
    (s = 1 ∨ s = 4 ∨ s.Prime) ∧
    (∀ p ∈ x.primeFactors, 3 ≤ s * x.factorization p) ∧
    (x = 2 → s.Prime ∧ 1231 < s ∧ ∀ i, f i = s) ∧
    f 0 = s ∧ (∀ p, f (p + 1) =
      if p.Prime ∧ ¬ p ∣ f p ∧ p ∣ x ^ (f p).gcd (p - 1) - 1 ∧
          ¬ p ^ 2 ∣ x ^ (p - 1) - 1 then f p * p else f p) ∧
    ∃ B, ∀ i, f i ≤ B

section Details

lemma geom_prime {a p : ℕ} (ha : 1 ≤ a) (hp : p ∣ a - 1) (t : ℕ) :
    p ∣ ∑ i ∈ Finset.range t, a^i ↔ p ∣ t := by
  have he : (a : ZMod p) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha, Nat.cast_one, sub_eq_zero] at hp
    exact hp
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff t]
  simp [Nat.cast_sum, he]

lemma second_power {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hpa : p ∣ a - 1) (t : ℕ) :
    p^2 ∣ a^t - 1 ↔ p^2 ∣ a - 1 ∨ p ∣ t := by
  rw [← geom_sum_mul_of_one_le ha t]
  constructor
  · intro h
    by_cases ht : p ∣ t
    · exact Or.inr ht
    have hcop := hp.coprime_iff_not_dvd.mpr (mt (geom_prime ha hpa t).mp ht)
    exact Or.inl ((hcop.pow_left 2).dvd_of_dvd_mul_left h)
  · rintro (h | h)
    · exact dvd_mul_of_dvd_right h _
    · rw [sq]
      exact mul_dvd_mul ((geom_prime ha hpa t).mpr h) hpa

lemma automatic_square {x d p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (hpd : p ∣ d) (hpx : p ∣ x^d - 1) : p^2 ∣ x^d - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hpd
  rw [hk, mul_comm p k, pow_mul] at hpx ⊢
  have hkpos : 1 ≤ x^k := Nat.one_le_pow k x hx
  have h : p ∣ x^k - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow p _ hkpos),
      Nat.cast_pow, ZMod.pow_card] at hpx
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hkpos]
    exact hpx
  exact (second_power hkpos hp h p).mpr (Or.inr dvd_rfl)

theorem force_factor {x m d p : ℕ} (hx : 1 < x) (hm : 0 < m)
    (hf : (2 : ℕ).Full (x^m - 1)) (hdm : d ∣ m) (hp : p.Prime)
    (hd : p ∣ x^d - 1) (hsimple : ¬p^2 ∣ x^d - 1) : p ∣ m := by
  have hmnz := (Nat.sub_pos_of_lt (one_lt_pow₀ hx hm.ne')).ne'
  have hpm := dvd_trans hd (Nat.pow_sub_one_dvd_pow_sub_one x hdm)
  have h := hf p (hp.mem_primeFactors hpm hmnz)
  obtain ⟨k, rfl⟩ := hdm
  rw [pow_mul] at h
  have hpk := ((second_power (Nat.one_le_pow d x (by omega)) hp hd k).mp h).resolve_left hsimple
  exact dvd_mul_of_dvd_right hpk _

theorem power_descent {x m d : ℕ} (hx : 1 < x) (hm : 0 < m)
    (hf : (2 : ℕ).Full (x^m - 1)) (hdm : d ∣ m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ d) :
    (2 : ℕ).Full (x^d - 1) := by
  intro p hp
  obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  by_contra h
  have hpm := force_factor hx hm hf hdm hpp hd h
  exact h (automatic_square (by omega) hpp (hs p hpp hpm) hd)

/-- A square in the larger exponent descends if the prime does not
divide that exponent. -/
lemma square_back {x a b p : ℕ} (hx : 1 < x) (hp : p.Prime) (hab : a ∣ b)
    (hpb : ¬ p ∣ b) (ha : p ∣ x ^ a - 1) (hb : p ^ 2 ∣ x ^ b - 1) :
    p ^ 2 ∣ x ^ a - 1 := by
  obtain ⟨k, rfl⟩ := hab
  rw [pow_mul] at hb
  exact ((second_power (Nat.one_le_pow _ _ (by omega : 0 < x)) hp ha k).mp hb).resolve_right
    (fun hk => hpb (dvd_mul_of_dvd_right hk _))

/-- The trigger at p can be computed with exponents at most p - 1.
Only divisibility by p and the gcd with p - 1 are needed from m. -/
lemma local_test {x : ℕ} (hx : 1 < x) (m p : ℕ) :
    (p.Prime ∧ p ∣ x ^ m - 1 ∧ ¬ p ^ 2 ∣ x ^ m - 1) ↔
      (p.Prime ∧ ¬ p ∣ m ∧ p ∣ x ^ m.gcd (p - 1) - 1 ∧ ¬ p ^ 2 ∣ x ^ (p - 1) - 1) := by
  constructor
  · rintro ⟨hp, hd, hn⟩
    have hpm : ¬ p ∣ m := fun h => hn (automatic_square (by omega) hp h hd)
    have hm : m ≠ 0 := fun h => hpm (h ▸ dvd_zero _)
    let : Fact p.Prime := ⟨hp⟩
    have hx1 : (x : ZMod p) ^ m = 1 := by
      rwa [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_lt_pow₀ hx hm).le, Nat.cast_pow,
        Nat.cast_one, sub_eq_zero] at hd
    have hxp : (x : ZMod p) ≠ 0 := by
      intro h
      rw [h, zero_pow hm] at hx1
      exact zero_ne_one hx1
    have hg : p ∣ x ^ m.gcd (p - 1) - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0 < x)),
        Nat.cast_pow, Nat.cast_one, sub_eq_zero, ← orderOf_dvd_iff_pow_eq_one]
      exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx1) (ZMod.orderOf_dvd_card_sub_one hxp)
    refine ⟨hp, hpm, hg, fun h => hn ?_⟩
    have h2 := hp.two_le
    have hnp : ¬ p ∣ p - 1 := fun h => by
      have := Nat.le_of_dvd (by omega : 0 < p - 1) h
      omega
    exact dvd_trans (square_back hx hp (Nat.gcd_dvd_right _ _) hnp hg h)
      (Nat.pow_sub_one_dvd_pow_sub_one x (Nat.gcd_dvd_left ..))
  · rintro ⟨hp, hpm, hg, hn⟩
    refine ⟨hp, dvd_trans hg (Nat.pow_sub_one_dvd_pow_sub_one x (Nat.gcd_dvd_left ..)), ?_⟩
    intro h
    exact hn (dvd_trans (square_back hx hp (Nat.gcd_dvd_left ..) hpm hg h)
      (Nat.pow_sub_one_dvd_pow_sub_one x (Nat.gcd_dvd_right ..)))

/-- Raising y to a prime power with prime exponent at least q cannot
introduce q as a new divisor of y - 1. The order divides both p and q - 1. -/
lemma no_smaller_prime {y p q : ℕ} (hy : 1 ≤ y) (hp : p.Prime) (hq : q.Prime)
    (hle : q ≤ p) (hd : q ∣ y ^ p - 1) : q ∣ y - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow p y hy),
    Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hd
  have hn : (y : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hd
    exact zero_ne_one hd
  have ho := orderOf_dvd_of_pow_eq_one hd
  rcases (Nat.dvd_prime hp).mp ho with h | h
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hy, Nat.cast_one, sub_eq_zero]
    simpa only [h, pow_one] using pow_orderOf_eq_one (y : ZMod q)
  · have hd' := ZMod.orderOf_dvd_card_sub_one hn
    rw [h] at hd'
    have h2 := hq.two_le
    have := Nat.le_of_dvd (by omega : 0 < q - 1) hd'
    omega

variable {x s : ℕ} {f : ℕ → ℕ}
variable (step : ∀ p, f (p + 1) =
  if p.Prime ∧ p ∣ x ^ f p - 1 ∧ ¬ p ^ 2 ∣ x ^ f p - 1 then f p * p else f p)
include step

lemma scan_mono : Monotone f := by
  apply monotone_nat_of_le_succ
  intro p
  rw [step p]
  split_ifs with h
  · exact Nat.le_mul_of_pos_right _ h.1.pos
  · exact le_rfl

lemma seed_dvd (h0 : f 0 = s) (i : ℕ) : s ∣ f i := by
  induction i with
  | zero => exact h0 ▸ dvd_refl _
  | succ i ih =>
    rw [step]
    split_ifs
    · exact dvd_mul_of_dvd_left ih _
    · exact ih

/-- Every exponent reached is forced, even before termination. -/
lemma scan_dvd (hx : 1 < x) (h0 : f 0 = s) {m : ℕ} (hm : 0 < m) (hs : s ∣ m)
    (hfull : (2 : ℕ).Full (x ^ m - 1)) (i : ℕ) : f i ∣ m := by
  induction i with
  | zero => rwa [h0]
  | succ i ih =>
    rw [step]
    split_ifs with h
    · obtain ⟨hp, hd, hn⟩ := h
      have hmn := (Nat.sub_pos_of_lt (one_lt_pow₀ hx hm.ne')).ne'
      have h2 := hfull i (hp.mem_primeFactors
        (dvd_trans hd (Nat.pow_sub_one_dvd_pow_sub_one x ih)) hmn)
      obtain ⟨k, hk⟩ := ih
      rw [hk, pow_mul] at h2
      rw [hk]
      exact mul_dvd_mul_left _ (((second_power (Nat.one_le_pow _ _ (by omega : 0 < x))
        hp hd k).mp h2).resolve_left hn)
    · exact ih

/-- After step i, no prime below i occurs to exponent one. -/
lemma scan_invariant (hx : 1 < x) (i : ℕ) :
    ∀ q : ℕ, q.Prime → q < i → q ∣ x ^ f i - 1 → q ^ 2 ∣ x ^ f i - 1 := by
  induction i with
  | zero => intro q _ h; omega
  | succ i ih =>
    intro q hq hlt
    rw [step]
    split_ifs with h
    · rw [pow_mul]
      intro hd
      have ha := Nat.one_le_pow (f i) x (by omega)
      have hq' := no_smaller_prime ha h.1 hq (by omega) hd
      apply (second_power ha hq hq' i).mpr
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt | rfl
      · exact Or.inl (ih q hq hlt hq')
      · exact Or.inr dvd_rfl
    · intro hd
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt | rfl
      · exact ih q hq hlt hd
      · exact Classical.byContradiction fun hn => h ⟨hq, hd, hn⟩

omit step in
lemma successful_lcm {m : ℕ} (hx : 1 < x) (hm : 0 < m) (hs : s ∣ m)
    (hf : (2 : ℕ).Full (x^m - 1)) :
    (2 : ℕ).Full (x^(s.lcm (radical m)) - 1) := by
  apply power_descent hx hm hf (Nat.lcm_dvd hs radical_dvd_self)
  intro p hp hd
  apply dvd_trans _ (Nat.dvd_lcm_right s (radical m))
  exact Nat.dvd_of_mem_primeFactors (by rw [Nat.primeFactors_radical]
                                        exact hp.mem_primeFactors hd hm.ne')

omit step in
theorem bounded_scan : H1 := by
  rintro x s f hx hs h0 step ⟨B, hb⟩
  have hbdd : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨i, rfl⟩; exact hb i⟩
  obtain ⟨j, hj⟩ := Nat.sSup_mem (Set.range_nonempty f) hbdd
  have he (i : ℕ) (hi : j ≤ i) : f i = f j :=
    le_antisymm (hj.symm ▸ le_csSup hbdd (Set.mem_range_self i)) (scan_mono step hi)
  have hp : 0 < f j := lt_of_lt_of_le (h0.symm ▸ hs) (scan_mono step (Nat.zero_le j))
  refine ⟨j, hp, seed_dvd step h0 j, ?_, he, ?_⟩
  · intro q hmem
    obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hmem
    have hh := scan_invariant step hx (j + q + 1) q hq (by omega)
    rw [he _ (by omega)] at hh
    exact hh hd
  · intro m hm hsm hf
    have hd : s.lcm (radical m) ∣ m := Nat.lcm_dvd hsm radical_dvd_self
    exact scan_dvd step hx h0 (Nat.pos_of_dvd_of_pos hd hm) (Nat.dvd_lcm_left _ _)
      (successful_lcm hx hm hsm hf) j

omit step in
theorem scan_iff (hx : 1 < x) (hs : 0 < s) (h0 : f 0 = s)
    (hstep : ∀ p, f (p + 1) =
      if p.Prime ∧ p ∣ x ^ f p - 1 ∧ ¬ p ^ 2 ∣ x ^ f p - 1 then f p * p else f p) :
    (∃ B, ∀ i, f i ≤ B) ↔ ∃ m : ℕ, 0 < m ∧ s ∣ m ∧ (2 : ℕ).Full (x ^ m - 1) := by
  constructor
  · intro hb
    obtain ⟨j, hj, hd, hf, _⟩ := bounded_scan x s f hx hs h0 hstep hb
    exact ⟨f j, hj, hd, hf⟩
  · rintro ⟨m, hm, hd, hf⟩
    exact ⟨m, fun i => Nat.le_of_dvd hm (scan_dvd hstep hx h0 hm hd hf i)⟩

end Details

/-
Candidates for factors of composite Mersenne numbers are drawn from
https://oeis.org/A136030/b136030.txt and for prime ones from
https://oeis.org/A000043. FactorDB contributed factorizations of auxiliary
integers in the certificates. Neither source is assumed in the proof.
The following binary Lucas certificate lemmas come from the credited
LTS Wiki entries, in turn adapted from oeis-a113890.R1.H1.R1.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a108068.R3.H2.R1.lean#L323-L333 (via LTS Wiki)
private theorem prime_of_factorial_gcd {m c : ℕ} (hm : 1 < m)
    (hu : m < (c+1)^2) (h : m.gcd c.factorial = 1) : m.Prime := by
  by_contra hn
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hn
  have hb : m.minFac ≤ c := by
    by_contra! hlarge
    nlinarith [Nat.mul_self_le_mul_self (show c+1 ≤ m.minFac by omega)]
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd m) (hp.dvd_factorial.mpr hb)
  rw [h, Nat.dvd_one] at hd
  exact hp.ne_one hd

/-- A factorial gcd rules out all nontrivial divisors below the square root. -/
lemma smallPrime_iff {p : ℕ} : (if p < 45 then decide (Nat.Prime p) else decide (p < 2000 ∧ Nat.gcd p (Nat.factorial 44) = 1)) = true ↔ p < 2000 ∧ p.Prime := by
  split_ifs with h
  · rw [decide_eq_true_eq]
    exact ⟨fun hp => ⟨by omega, hp⟩, And.right⟩
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, hg⟩
    refine ⟨hlt, ?_⟩
    exact prime_of_factorial_gcd (by omega) (by norm_num; omega) hg
  · rintro ⟨hlt, hp⟩
    refine ⟨hlt, ?_⟩
    exact hp.coprime_iff_not_dvd.mpr (fun hd => h ((hp.dvd_factorial.mp hd).trans_lt
      (by decide : 44 < 45)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a108518.R1.H1.lean#L16-L34 (via LTS Wiki)
private lemma binaryPower (p f a e : ℕ) :
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%p)
      (fun _ recur b j =>
        if j = 0 then 1%p
        else if j%2 = 0 then recur (b*b%p) (j/2)
        else b * recur (b*b%p) (j/2) % p) f a e = a^e%p := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    dsimp only
    split_ifs with zero even
    · subst e; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2
      omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two,
        ← pow_mul, ← pow_succ']
      congr 2
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a108518.R1.H1.lean#L36-L48 (via LTS Wiki)
private lemma listPrimeFactor {q : ℕ} (prime : q.Prime) (fs : List (ℕ × ℕ))
    (known : ∀ x ∈ fs, x.1.Prime)
    (divides : q ∣ (fs.map fun x => x.1 ^ x.2).prod) :
    ∃ x ∈ fs, q = x.1 := by
  induction fs with
  | nil => simp at divides; exact (prime.ne_one divides).elim
  | cons z zs ih =>
    simp only [List.map_cons, List.prod_cons] at divides
    rcases prime.dvd_mul.mp divides with left | right
    · exact ⟨z, by simp, (Nat.prime_dvd_prime_iff_eq prime
        (known z (by simp))).mp (prime.dvd_of_dvd_pow left)⟩
    · obtain ⟨w, hw, he⟩ := ih (fun x hx => known x (List.mem_cons_of_mem _ hx)) right
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a108518.R1.H1.lean#L51-L75 (via LTS Wiki)
private theorem prime_of_binary_lucas_certificate (p a : ℕ) (fs : List (ℕ × ℕ)) (hp : 2 ≤ p)
    (prod : (fs.map fun x => x.1 ^ x.2).prod = p-1)
    (known : ∀ x ∈ fs, x.1.Prime)
    (checked :
      let power := fun e : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%p)
          (fun _ recur b j => if j = 0 then 1%p
            else if j%2 = 0 then recur (b*b%p) (j/2)
            else b * recur (b*b%p) (j/2) % p) (e.log2+1) a e
      power (p-1) = 1 ∧ fs.all (fun x => decide (power ((p-1)/x.1) ≠ 1)) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · have one : a^(p-1)%p = 1 := (binaryPower p ((p-1).log2+1) a (p-1)).symm.trans checked.1
    have castOne : ((a^(p-1) : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, one, Nat.cast_one]
    simpa only [Nat.cast_pow] using castOne
  · intro q hq hd
    obtain ⟨x,hx,rfl⟩ := listPrimeFactor hq fs known (prod.symm ▸ hd)
    intro bad
    have one : a^((p-1)/x.1)%p = 1%p := by
      rw [← ZMod.natCast_eq_natCast_iff']
      simpa only [Nat.cast_pow, Nat.cast_one] using bad
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at one
    exact (of_decide_eq_true (List.all_eq_true.mp checked.2 x hx))
      ((binaryPower p (((p-1)/x.1).log2+1) a ((p-1)/x.1)).trans one)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a108518.R1.H1.lean#L79-L110 (via LTS Wiki)
lemma table_sound (cs : List (ℕ × ℕ × List (ℕ × ℕ)))
    (checked : cs.all (fun row =>
      let p := row.1
      let a := row.2.1
      let fs := row.2.2
      let power := fun e : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%p)
          (fun _ recur b j => if j = 0 then 1%p
            else if j%2 = 0 then recur (b*b%p) (j/2)
            else b * recur (b*b%p) (j/2) % p) (e.log2+1) a e
      decide (2 ≤ p) && (decide ((fs.map fun x => x.1 ^ x.2).prod = p-1) &&
        (decide (power (p-1) = 1) && fs.all (fun x =>
          decide (x.1 < p) && (((if x.1 < 45 then decide (Nat.Prime x.1) else decide (x.1 < 2000 ∧ Nat.gcd x.1 (Nat.factorial 44) = 1)) ||
            (cs.map Prod.fst).contains x.1) && decide (power ((p-1)/x.1) ≠ 1)))))) = true) :
    ∀ p ∈ cs.map Prod.fst, p.Prime := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro mem
    obtain ⟨⟨m, a, fs⟩, hin, eq⟩ := List.mem_map.mp mem
    change m = p at eq
    subst m
    have hrow := List.all_eq_true.mp checked (p,a,fs) hin
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow
    obtain ⟨hp, prod, one, fac⟩ := hrow
    apply prime_of_binary_lucas_certificate p a fs hp prod
    · intro x hx
      rcases (fac x hx).2.1 with small | earlier
      · exact (smallPrime_iff.mp small).2
      · exact ih _ (fac x hx).1 (List.contains_iff_mem.mp earlier)
    · refine ⟨one, List.all_eq_true.mpr ?_⟩
      intro x hx
      exact decide_eq_true (fac x hx).2.2

lemma exclude_by_prime {p : ℕ} (h : (mersenne p).Prime) :
    ¬(2 : ℕ).Full (2^p - 1) := by
  change Nat.Prime (2^p - 1) at h
  intro hf
  have hpow := hf _ (h.mem_primeFactors dvd_rfl h.ne_zero)
  have he := (h.pow_dvd_iff_le_factorization h.ne_zero).mp hpow
  rw [h.factorization_self] at he
  omega

lemma exclude_by_list (cs : List (ℕ × ℕ × List (ℕ × ℕ))) (qs : List (ℕ × ℕ))
    (hprime : ∀ p ∈ cs.map Prod.fst, p.Prime)
    (hgood : qs.all (fun v =>
        let p := v.1
        let q := v.2
        ((if q < 45 then decide (Nat.Prime q) else decide (q < 2000 ∧ Nat.gcd q (Nat.factorial 44) = 1)) || (cs.map Prod.fst).contains q) &&
          decide (q ∣ 2^p - 1 ∧ ¬ q^2 ∣ 2^p - 1)) = true) :
    ∀ p ∈ qs.map Prod.fst, ¬ (2 : ℕ).Full (2^p - 1) := by
  intro p hp hf
  obtain ⟨⟨r, q⟩, hq, he⟩ := List.mem_map.mp hp
  change r = p at he
  subst r
  have ht := List.all_eq_true.mp hgood (p, q) hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
  obtain ⟨hpr, hd, hn⟩ := ht
  have hqp : q.Prime := hpr.elim (fun ht => (smallPrime_iff.mp ht).2) (fun h => hprime _ (List.contains_iff_mem.mp h))
  have hne : (2 : ℕ)^p - 1 ≠ 0 := by
    intro he
    exact hn (he ▸ dvd_zero _)
  exact hn (hf q (hqp.mem_primeFactors hd hne))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem prime_exponents :
    ∀ p ∈ [2,3,5,7,13,17,19,31,61,89,107,127,521,607], ¬(2 : ℕ).Full (2^p - 1) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_by_prime (by decide)
  all_goals exact exclude_by_prime (lucas_lehmer_sufficiency _ (by decide) (by norm_num))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch0 :
    ∀ p ∈ [11, 23, 29, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 97], ¬ (2 : ℕ).Full (2^p - 1) := by
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2351, 13, [(2, 1), (5, 2), (47, 1)]),
    (2677, 2, [(2, 2), (3, 1), (223, 1)]),
    (2687, 5, [(2, 1), (17, 1), (79, 1)]),
    (6361, 19, [(2, 3), (3, 1), (5, 1), (53, 1)]),
    (11447, 5, [(2, 1), (59, 1), (97, 1)]),
    (13367, 5, [(2, 1), (41, 1), (163, 1)]),
    (179951, 7, [(2, 1), (5, 2), (59, 1), (61, 1)]),
    (228479, 11, [(2, 1), (71, 1), (1609, 1)]),
    (193707721, 59, [(2, 3), (3, 3), (5, 1), (67, 1), (2677, 1)])
  ]
  exact exclude_by_list cs [(11, 23), (23, 47), (29, 233), (37, 223), (41, 13367), (43, 431), (47, 2351), (53, 6361), (59, 179951), (67, 193707721), (71, 228479), (73, 439), (79, 2687), (83, 167), (97, 11447)]
    (table_sound cs (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch1 :
    ∀ p ∈ [101, 103, 109, 113, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181], ¬ (2 : ℕ).Full (2^p - 1) := by
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (3391, 3, [(2, 1), (3, 1), (5, 1), (113, 1)]),
    (4523, 5, [(2, 1), (7, 1), (17, 1), (19, 1)]),
    (8779, 11, [(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]),
    (18121, 23, [(2, 3), (3, 1), (5, 1), (151, 1)]),
    (31981, 6, [(2, 2), (3, 1), (5, 1), (13, 1), (41, 1)]),
    (43441, 11, [(2, 4), (3, 1), (5, 1), (181, 1)]),
    (44029, 6, [(2, 2), (3, 2), (1223, 1)]),
    (59497, 15, [(2, 3), (3, 1), (37, 1), (67, 1)]),
    (150287, 5, [(2, 1), (163, 1), (461, 1)]),
    (278557, 2, [(2, 2), (3, 1), (139, 1), (167, 1)]),
    (344263, 6, [(2, 1), (3, 1), (181, 1), (317, 1)]),
    (730753, 5, [(2, 7), (3, 1), (11, 1), (173, 1)]),
    (2349023, 5, [(2, 1), (13, 1), (167, 1), (541, 1)]),
    (6994333, 6, [(2, 2), (3, 2), (37, 1), (59, 1), (89, 1)]),
    (27977333, 2, [(2, 2), (6994333, 1)]),
    (745988807, 5, [(2, 1), (107, 1), (109, 1), (31981, 1)]),
    (852133201, 17, [(2, 4), (3, 1), (5, 2), (157, 1), (4523, 1)]),
    (2550183799, 11, [(2, 1), (3, 1), (83, 2), (103, 1), (599, 1)]),
    (7175817973, 2, [(2, 2), (3, 3), (193, 1), (344263, 1)]),
    (5625767248687, 3, [(2, 1), (3, 2), (13, 1), (37, 1), (53, 1), (139, 1), (193, 1), (457, 1)]),
    (7432339208719, 3, [(2, 1), (3, 1), (101, 1), (44029, 1), (278557, 1)]),
    (37888318897441, 14, [(2, 5), (3, 1), (5, 1), (11, 1), (7175817973, 1)]),
    (32032215596496435569, 3, [(2, 4), (137, 1), (8779, 1), (59497, 1), (27977333, 1)]),
    (86656268566282183151, 11, [(2, 1), (5, 2), (149, 1), (307, 1), (37888318897441, 1)])
  ]
  exact exclude_by_list cs [(101, 7432339208719), (103, 2550183799), (109, 745988807), (113, 3391), (131, 263), (137, 32032215596496435569), (139, 5625767248687), (149, 86656268566282183151), (151, 18121), (157, 852133201), (163, 150287), (167, 2349023), (173, 730753), (179, 359), (181, 43441)]
    (table_sound cs (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch2 :
    ∀ p ∈ [191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269], ¬ (2 : ℕ).Full (2^p - 1) := by
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2141, 2, [(2, 2), (5, 1), (107, 1)]),
    (5333, 2, [(2, 2), (31, 1), (43, 1)]),
    (7487, 5, [(2, 1), (19, 1), (197, 1)]),
    (11411, 7, [(2, 1), (5, 1), (7, 1), (163, 1)]),
    (15193, 5, [(2, 3), (3, 2), (211, 1)]),
    (18287, 5, [(2, 1), (41, 1), (223, 1)]),
    (23671, 3, [(2, 1), (3, 2), (5, 1), (263, 1)]),
    (1504073, 3, [(2, 3), (229, 1), (821, 1)]),
    (3690437, 2, [(2, 2), (173, 1), (5333, 1)]),
    (7812551, 13, [(2, 1), (5, 2), (37, 1), (41, 1), (103, 1)]),
    (13821503, 5, [(2, 1), (61, 1), (193, 1), (587, 1)]),
    (13822297, 5, [(2, 3), (3, 1), (269, 1), (2141, 1)]),
    (22000409, 3, [(2, 3), (241, 1), (11411, 1)]),
    (1218757957, 5, [(2, 2), (3, 1), (13, 1), (7812551, 1)]),
    (2328563701, 2, [(2, 2), (3, 4), (5, 2), (23, 1), (29, 1), (431, 1)]),
    (164504919713, 3, [(2, 5), (7, 1), (199, 1), (3690437, 1)]),
    (535006138814359, 3, [(2, 1), (3, 1), (149, 1), (257, 1), (2328563701, 1)]),
    (26986333437777017, 3, [(2, 3), (89, 1), (137, 1), (227, 1), (1218757957, 1)])
  ]
  exact exclude_by_list cs [(191, 383), (193, 13821503), (197, 7487), (199, 164504919713), (211, 15193), (223, 18287), (227, 26986333437777017), (229, 1504073), (233, 1399), (239, 479), (241, 22000409), (251, 503), (257, 535006138814359), (263, 23671), (269, 13822297)]
    (table_sound cs (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch3 :
    ∀ p ∈ [271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359], ¬ (2 : ℕ).Full (2^p - 1) := by
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (5449, 7, [(2, 3), (3, 1), (227, 1)]),
    (5527, 5, [(2, 1), (3, 2), (307, 1)]),
    (8081, 3, [(2, 4), (5, 1), (101, 1)]),
    (9511, 3, [(2, 1), (3, 1), (5, 1), (317, 1)]),
    (9623, 5, [(2, 1), (17, 1), (283, 1)]),
    (13267, 3, [(2, 1), (3, 2), (11, 1), (67, 1)]),
    (14897, 3, [(2, 4), (7, 2), (19, 1)]),
    (18199, 11, [(2, 1), (3, 3), (337, 1)]),
    (22109, 2, [(2, 2), (5527, 1)]),
    (56377, 5, [(2, 3), (3, 5), (29, 1)]),
    (80929, 19, [(2, 5), (3, 2), (281, 1)]),
    (398143, 3, [(2, 1), (3, 3), (73, 1), (101, 1)]),
    (931921, 47, [(2, 4), (3, 1), (5, 1), (11, 1), (353, 1)]),
    (1121297, 3, [(2, 4), (11, 1), (23, 1), (277, 1)]),
    (5344847, 5, [(2, 1), (13, 1), (311, 1), (661, 1)]),
    (10960009, 13, [(2, 3), (3, 1), (313, 1), (1459, 1)]),
    (14608903, 3, [(2, 1), (3, 1), (7, 1), (11, 1), (103, 1), (307, 1)]),
    (32717621, 3, [(2, 2), (5, 1), (13, 1), (19, 1), (37, 1), (179, 1)]),
    (65435243, 2, [(2, 1), (32717621, 1)]),
    (253791887, 5, [(2, 1), (41, 1), (383, 1), (8081, 1)]),
    (4568253967, 3, [(2, 1), (3, 2), (253791887, 1)]),
    (15242475217, 11, [(2, 4), (3, 1), (53, 1), (271, 1), (22109, 1)]),
    (493649414941, 6, [(2, 2), (3, 1), (5, 1), (11, 1), (13267, 1), (56377, 1)]),
    (1779973928671, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (61, 1), (349, 1), (398143, 1)]),
    (16937389168607, 5, [(2, 1), (17, 1), (23, 1), (331, 1), (65435243, 1)]),
    (65143301569421, 2, [(2, 2), (5, 1), (23, 1), (31, 1), (4568253967, 1)]),
    (14143189112952632419639, 3, [(2, 1), (3, 1), (7, 1), (347, 1), (14897, 1), (65143301569421, 1)]),
    (40122362455616221971122353, 13, [(2, 4), (3, 1), (7, 1), (127, 1), (293, 1), (1193, 1), (5449, 1), (493649414941, 1)])
  ]
  exact exclude_by_list cs [(271, 15242475217), (277, 1121297), (281, 80929), (283, 9623), (293, 40122362455616221971122353), (307, 14608903), (311, 5344847), (313, 10960009), (317, 9511), (331, 16937389168607), (337, 18199), (347, 14143189112952632419639), (349, 1779973928671), (353, 931921), (359, 719)]
    (table_sound cs (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch4 :
    ∀ p ∈ [367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449], ¬ (2 : ℕ).Full (2^p - 1) := by
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2351, 13, [(2, 1), (5, 2), (47, 1)]),
    (2383, 5, [(2, 1), (3, 1), (397, 1)]),
    (4549, 6, [(2, 2), (3, 1), (379, 1)]),
    (4703, 5, [(2, 1), (2351, 1)]),
    (12479, 23, [(2, 1), (17, 1), (367, 1)]),
    (14519, 13, [(2, 1), (7, 1), (17, 1), (61, 1)]),
    (15473, 3, [(2, 4), (967, 1)]),
    (56437, 2, [(2, 2), (3, 1), (4703, 1)]),
    (58171, 2, [(2, 1), (3, 1), (5, 1), (7, 1), (277, 1)]),
    (65111, 7, [(2, 1), (5, 1), (17, 1), (383, 1)]),
    (225749, 2, [(2, 2), (56437, 1)]),
    (451499, 2, [(2, 1), (225749, 1)]),
    (1256303, 5, [(2, 1), (449, 1), (1399, 1)]),
    (1440847, 17, [(2, 1), (3, 2), (11, 1), (19, 1), (383, 1)]),
    (2348539, 3, [(2, 1), (3, 1), (37, 1), (71, 1), (149, 1)]),
    (5417989, 2, [(2, 2), (3, 1), (451499, 1)]),
    (25569151, 3, [(2, 1), (3, 1), (5, 2), (373, 1), (457, 1)]),
    (56478911, 11, [(2, 1), (5, 1), (389, 1), (14519, 1)]),
    (104110607, 5, [(2, 1), (283, 1), (419, 1), (439, 1)]),
    (180818808679, 13, [(2, 1), (3, 3), (379, 1), (571, 1), (15473, 1)]),
    (729219629819, 2, [(2, 1), (1231, 1), (4549, 1), (65111, 1)]),
    (856971565399, 11, [(2, 1), (3, 2), (13, 1), (157, 1), (401, 1), (58171, 1)]),
    (4480666067023, 3, [(2, 1), (3, 1), (337, 1), (409, 1), (5417989, 1)]),
    (614002928307599, 17, [(2, 1), (421, 1), (729219629819, 1)]),
    (22086765417396827057, 3, [(2, 4), (7, 1), (13, 3), (61, 1), (433, 1), (1447, 1), (2348539, 1)])
  ]
  exact exclude_by_list cs [(367, 12479), (373, 25569151), (379, 180818808679), (383, 1440847), (389, 56478911), (397, 2383), (401, 856971565399), (409, 4480666067023), (419, 839), (421, 614002928307599), (431, 863), (433, 22086765417396827057), (439, 104110607), (443, 887), (449, 1256303)]
    (table_sound cs (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch5 :
    ∀ p ∈ [457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 523, 541, 547, 557, 563], ¬ (2 : ℕ).Full (2^p - 1) := by
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2671, 7, [(2, 1), (3, 1), (5, 1), (89, 1)]),
    (2767, 3, [(2, 1), (3, 1), (461, 1)]),
    (2903, 5, [(2, 1), (1451, 1)]),
    (3343, 5, [(2, 1), (3, 1), (557, 1)]),
    (4759, 3, [(2, 1), (3, 1), (13, 1), (61, 1)]),
    (4871, 11, [(2, 1), (5, 1), (487, 1)]),
    (5471, 7, [(2, 1), (5, 1), (547, 1)]),
    (7507, 2, [(2, 1), (3, 3), (139, 1)]),
    (11113, 13, [(2, 3), (3, 1), (463, 1)]),
    (16493, 2, [(2, 2), (7, 1), (19, 1), (31, 1)]),
    (20959, 7, [(2, 1), (3, 1), (7, 1), (499, 1)]),
    (32987, 2, [(2, 1), (16493, 1)]),
    (34849, 7, [(2, 5), (3, 2), (11, 2)]),
    (206249, 3, [(2, 3), (7, 1), (29, 1), (127, 1)]),
    (659741, 2, [(2, 2), (5, 1), (32987, 1)]),
    (862249, 14, [(2, 3), (3, 1), (37, 1), (971, 1)]),
    (1525873, 10, [(2, 4), (3, 1), (83, 1), (383, 1)]),
    (2066551, 6, [(2, 1), (3, 1), (5, 2), (23, 1), (599, 1)]),
    (2507339, 2, [(2, 1), (167, 1), (7507, 1)]),
    (5277929, 3, [(2, 3), (659741, 1)]),
    (12619129, 7, [(2, 3), (3, 1), (509, 1), (1033, 1)]),
    (15316351, 12, [(2, 1), (3, 1), (5, 2), (7, 1), (29, 1), (503, 1)]),
    (33385343, 5, [(2, 1), (479, 1), (34849, 1)]),
    (108467129, 3, [(2, 3), (7, 1), (11, 1), (37, 1), (4759, 1)]),
    (121606801, 19, [(2, 4), (3, 1), (5, 2), (7, 1), (31, 1), (467, 1)]),
    (150327409, 39, [(2, 4), (3, 1), (7, 1), (11, 1), (89, 1), (457, 1)]),
    (3767822347, 3, [(2, 1), (3, 1), (41, 1), (15316351, 1)]),
    (4312790327, 5, [(2, 1), (13, 1), (379, 1), (541, 1), (809, 1)]),
    (9317339180861, 2, [(2, 2), (5, 1), (61, 1), (1447, 1), (5277929, 1)]),
    (3213684984979279, 3, [(2, 1), (3, 2), (53, 1), (503, 1), (2671, 1), (2507339, 1)]),
    (7877057376209393, 3, [(2, 4), (7, 1), (157, 1), (173, 1), (1697, 1), (1525873, 1)]),
    (13093594291836941, 2, [(2, 2), (5, 1), (7, 1), (862249, 1), (108467129, 1)]),
    (6975335691027713329, 7, [(2, 4), (3, 1), (11, 1), (17, 1), (206249, 1), (3767822347, 1)]),
    (2815747080256641401887817, 3, [(2, 3), (29, 1), (563, 1), (797, 1), (2903, 1), (9317339180861, 1)]),
    (79834181804307294870204091, 15, [(2, 1), (3, 2), (5, 1), (7, 1), (37, 1), (491, 1), (6975335691027713329, 1)]),
    (160188778313202118610543685368878688932828701136501444932217468039063, 5, [(2, 1), (3, 2), (523, 1), (2066551, 1), (7877057376209393, 1), (13093594291836941, 1), (79834181804307294870204091, 1)])
  ]
  exact exclude_by_list cs [(457, 150327409), (461, 2767), (463, 11113), (467, 121606801), (479, 33385343), (487, 4871), (491, 983), (499, 20959), (503, 3213684984979279), (509, 12619129), (523, 160188778313202118610543685368878688932828701136501444932217468039063), (541, 4312790327), (547, 5471), (557, 3343), (563, 2815747080256641401887817)]
    (table_sound cs (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch6 :
    ∀ p ∈ [569, 571, 577, 587, 593, 599, 601, 613, 617, 619, 631, 641, 643, 647, 653], ¬ (2 : ℕ).Full (2^p - 1) := by
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2441, 6, [(2, 3), (5, 1), (61, 1)]),
    (3181, 7, [(2, 2), (3, 1), (5, 1), (53, 1)]),
    (3463, 3, [(2, 1), (3, 1), (577, 1)]),
    (3607, 5, [(2, 1), (3, 1), (601, 1)]),
    (3671, 13, [(2, 1), (5, 1), (367, 1)]),
    (4603, 2, [(2, 1), (3, 1), (13, 1), (59, 1)]),
    (4621, 2, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]),
    (4789, 2, [(2, 2), (3, 2), (7, 1), (19, 1)]),
    (5711, 19, [(2, 1), (5, 1), (571, 1)]),
    (10243, 7, [(2, 1), (3, 2), (569, 1)]),
    (19087, 19, [(2, 1), (3, 1), (3181, 1)]),
    (32801, 3, [(2, 5), (5, 2), (41, 1)]),
    (35897, 3, [(2, 3), (7, 1), (641, 1)]),
    (40973, 2, [(2, 2), (10243, 1)]),
    (44053, 2, [(2, 2), (3, 1), (3671, 1)]),
    (59233, 5, [(2, 5), (3, 1), (617, 1)]),
    (104369, 3, [(2, 4), (11, 1), (593, 1)]),
    (110183, 5, [(2, 1), (89, 1), (619, 1)]),
    (554129, 3, [(2, 4), (59, 1), (587, 1)]),
    (3189281, 3, [(2, 5), (5, 1), (31, 1), (643, 1)]),
    (7696217, 3, [(2, 3), (11, 1), (19, 1), (4603, 1)]),
    (12005167, 3, [(2, 1), (3, 1), (61, 1), (32801, 1)]),
    (15854617, 5, [(2, 3), (3, 4), (43, 1), (569, 1)]),
    (78557207, 5, [(2, 1), (7, 1), (13, 1), (653, 1), (661, 1)]),
    (3097333087, 5, [(2, 1), (3, 1), (43, 1), (12005167, 1)]),
    (84977342579, 2, [(2, 1), (59, 1), (73, 1), (89, 1), (199, 1), (557, 1)]),
    (308203986653, 2, [(2, 2), (83, 1), (139, 1), (163, 1), (40973, 1)]),
    (44599476833089207, 3, [(2, 1), (3, 1), (7, 1), (47, 1), (613, 1), (4789, 1), (7696217, 1)]),
    (333628015107245479, 3, [(2, 1), (3, 1), (17, 1), (61, 1), (631, 1), (84977342579, 1)]),
    (78130810440315274711, 6, [(2, 1), (3, 1), (5, 1), (19087, 1), (44053, 1), (3097333087, 1)]),
    (16659379034607403556537, 3, [(2, 3), (599, 1), (2441, 1), (4621, 1), (308203986653, 1)]),
    (303303806129303896428103, 3, [(2, 1), (3, 1), (647, 1), (78130810440315274711, 1)])
  ]
  exact exclude_by_list cs [(569, 15854617), (571, 5711), (577, 3463), (587, 554129), (593, 104369), (599, 16659379034607403556537), (601, 3607), (613, 44599476833089207), (617, 59233), (619, 110183), (631, 333628015107245479), (641, 35897), (643, 3189281), (647, 303303806129303896428103), (653, 78557207)]
    (table_sound cs (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch7 :
    ∀ p ∈ [659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757], ¬ (2 : ℕ).Full (2^p - 1) := by
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2017, 5, [(2, 5), (3, 2), (7, 1)]),
    (2039, 7, [(2, 1), (1019, 1)]),
    (2161, 23, [(2, 4), (3, 3), (5, 1)]),
    (2549, 2, [(2, 2), (7, 2), (13, 1)]),
    (2803, 2, [(2, 1), (3, 1), (467, 1)]),
    (2897, 3, [(2, 4), (181, 1)]),
    (4003, 2, [(2, 1), (3, 1), (23, 1), (29, 1)]),
    (4159, 3, [(2, 1), (3, 3), (7, 1), (11, 1)]),
    (4663, 3, [(2, 1), (3, 2), (7, 1), (37, 1)]),
    (5347, 3, [(2, 1), (3, 5), (11, 1)]),
    (6257, 3, [(2, 4), (17, 1), (23, 1)]),
    (6911, 7, [(2, 1), (5, 1), (691, 1)]),
    (8069, 2, [(2, 2), (2017, 1)]),
    (8387, 2, [(2, 1), (7, 1), (599, 1)]),
    (9733, 2, [(2, 2), (3, 1), (811, 1)]),
    (10337, 3, [(2, 5), (17, 1), (19, 1)]),
    (10531, 3, [(2, 1), (3, 4), (5, 1), (13, 1)]),
    (12601, 11, [(2, 3), (3, 2), (5, 2), (7, 1)]),
    (16139, 2, [(2, 1), (8069, 1)]),
    (26263, 3, [(2, 1), (3, 2), (1459, 1)]),
    (27529, 7, [(2, 3), (3, 1), (31, 1), (37, 1)]),
    (27947, 2, [(2, 1), (89, 1), (157, 1)]),
    (28867, 3, [(2, 1), (3, 1), (17, 1), (283, 1)]),
    (31891, 2, [(2, 1), (3, 1), (5, 1), (1063, 1)]),
    (32083, 2, [(2, 1), (3, 1), (5347, 1)]),
    (38933, 2, [(2, 2), (9733, 1)]),
    (43633, 5, [(2, 4), (3, 3), (101, 1)]),
    (75323, 2, [(2, 1), (13, 1), (2897, 1)]),
    (77867, 2, [(2, 1), (38933, 1)]),
    (136453, 6, [(2, 2), (3, 1), (83, 1), (137, 1)]),
    (174533, 2, [(2, 2), (43633, 1)]),
    (192499, 2, [(2, 1), (3, 1), (32083, 1)]),
    (223577, 3, [(2, 3), (27947, 1)]),
    (226819, 10, [(2, 1), (3, 2), (12601, 1)]),
    (294641, 3, [(2, 4), (5, 1), (29, 1), (127, 1)]),
    (318781, 10, [(2, 2), (3, 2), (5, 1), (7, 1), (11, 1), (23, 1)]),
    (381209, 6, [(2, 3), (17, 1), (2803, 1)]),
    (796337, 3, [(2, 4), (71, 1), (701, 1)]),
    (9815263, 3, [(2, 1), (3, 1), (757, 1), (2161, 1)]),
    (15553567, 6, [(2, 1), (3, 3), (7, 1), (23, 1), (1789, 1)]),
    (27334859, 2, [(2, 1), (71, 1), (192499, 1)]),
    (28125557, 2, [(2, 2), (31, 1), (226819, 1)]),
    (51545167, 3, [(2, 1), (3, 1), (1373, 1), (6257, 1)]),
    (216868921, 7, [(2, 3), (3, 1), (5, 1), (709, 1), (2549, 1)]),
    (346787093, 2, [(2, 2), (1151, 1), (75323, 1)]),
    (393281503, 3, [(2, 1), (3, 1), (17, 1), (373, 1), (10337, 1)]),
    (581163767, 5, [(2, 1), (41, 1), (673, 1), (10531, 1)]),
    (926770231, 3, [(2, 1), (3, 2), (5, 1), (59, 1), (174533, 1)]),
    (1330270433, 3, [(2, 5), (61, 1), (661, 1), (1031, 1)]),
    (1943118631, 3, [(2, 1), (3, 2), (5, 1), (677, 1), (31891, 1)]),
    (25445635613, 2, [(2, 2), (409, 1), (15553567, 1)]),
    (32549889467, 2, [(2, 1), (149, 1), (4159, 1), (26263, 1)]),
    (73658966837, 3, [(2, 2), (7, 1), (13, 1), (1483, 1), (136453, 1)]),
    (694653525743, 5, [(2, 1), (11, 1), (113, 1), (733, 1), (381209, 1)]),
    (906642603313, 7, [(2, 4), (3, 1), (691, 1), (27334859, 1)]),
    (33877195768817, 3, [(2, 4), (31, 1), (359, 1), (6911, 1), (27529, 1)]),
    (165026424599843, 2, [(2, 1), (13, 1), (16139, 1), (393281503, 1)]),
    (1493786611256120143, 3, [(2, 1), (3, 1), (13, 1), (31, 1), (8387, 1), (73658966837, 1)]),
    (23401766943264967973, 2, [(2, 2), (11, 1), (13, 2), (337, 1), (367, 1), (25445635613, 1)]),
    (3446607317778383051693, 2, [(2, 2), (7, 1), (383, 1), (346787093, 1), (926770231, 1)]),
    (184603056517613273120809, 13, [(2, 3), (3, 1), (59, 1), (739, 1), (1069, 1), (165026424599843, 1)]),
    (2109778630646317174198939477, 5, [(2, 2), (3, 1), (29, 1), (1759, 1), (3446607317778383051693, 1)]),
    (895876043633028656126095642171, 3, [(2, 1), (3, 1), (5, 1), (4003, 1), (318781, 1), (23401766943264967973, 1)]),
    (158212937396407697209250301636369659183040437, 2, [(2, 2), (11, 1), (77867, 1), (51545167, 1), (895876043633028656126095642171, 1)]),
    (10231542111238616880222400518382715021920552625209, 11, [(2, 3), (3, 2), (1321, 1), (2039, 1), (4663, 1), (223577, 1), (33877195768817, 1), (1493786611256120143, 1)]),
    (57153577845175956660104422112625023924403288523842165197, 3, [(2, 2), (13, 2), (19, 1), (28125557, 1), (158212937396407697209250301636369659183040437, 1)]),
    (227640245125324450927745881868402667694620457976381782672549806487, 3, [(2, 1), (3, 2), (751, 1), (294641, 1), (57153577845175956660104422112625023924403288523842165197, 1)]),
    (17606291711815434037934881872331611670777491166445300472749449436575622328171096762265466521858927, 5, [(2, 1), (3, 1), (199, 1), (727, 1), (28867, 1), (32549889467, 1), (2109778630646317174198939477, 1), (10231542111238616880222400518382715021920552625209, 1)])
  ]
  exact exclude_by_list cs [(659, 1319), (661, 1330270433), (673, 581163767), (677, 1943118631), (683, 1367), (691, 906642603313), (701, 796337), (709, 216868921), (719, 1439), (727, 17606291711815434037934881872331611670777491166445300472749449436575622328171096762265466521858927), (733, 694653525743), (739, 184603056517613273120809), (743, 1487), (751, 227640245125324450927745881868402667694620457976381782672549806487), (757, 9815263)]
    (table_sound cs (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch8 :
    ∀ p ∈ [761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859], ¬ (2 : ℕ).Full (2^p - 1) := by
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2113, 5, [(2, 6), (3, 1), (11, 1)]),
    (2441, 6, [(2, 3), (5, 1), (61, 1)]),
    (2459, 2, [(2, 1), (1229, 1)]),
    (2789, 2, [(2, 2), (17, 1), (41, 1)]),
    (4567, 3, [(2, 1), (3, 1), (761, 1)]),
    (6857, 3, [(2, 3), (857, 1)]),
    (10259, 2, [(2, 1), (23, 1), (223, 1)]),
    (11471, 11, [(2, 1), (5, 1), (31, 1), (37, 1)]),
    (11743, 3, [(2, 1), (3, 1), (19, 1), (103, 1)]),
    (12821, 2, [(2, 2), (5, 1), (641, 1)]),
    (15737, 3, [(2, 3), (7, 1), (281, 1)]),
    (22943, 5, [(2, 1), (11471, 1)]),
    (25411, 7, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 2)]),
    (26849, 3, [(2, 5), (839, 1)]),
    (29761, 17, [(2, 6), (3, 1), (5, 1), (31, 1)]),
    (63409, 7, [(2, 4), (3, 1), (1321, 1)]),
    (66161, 3, [(2, 4), (5, 1), (827, 1)]),
    (72953, 3, [(2, 3), (11, 1), (829, 1)]),
    (326023, 3, [(2, 1), (3, 1), (67, 1), (811, 1)]),
    (765211, 2, [(2, 1), (3, 1), (5, 1), (23, 1), (1109, 1)]),
    (833309, 2, [(2, 2), (7, 1), (29761, 1)]),
    (846187, 2, [(2, 1), (3, 1), (11, 1), (12821, 1)]),
    (3900311, 7, [(2, 1), (5, 1), (17, 1), (22943, 1)]),
    (6864241, 33, [(2, 4), (3, 1), (5, 1), (37, 1), (773, 1)]),
    (7215601, 11, [(2, 4), (3, 1), (5, 2), (7, 1), (859, 1)]),
    (84901891, 2, [(2, 1), (3, 1), (5, 1), (241, 1), (11743, 1)]),
    (132005173, 2, [(2, 2), (3, 1), (13, 1), (846187, 1)]),
    (419273207, 5, [(2, 1), (11, 1), (139, 1), (167, 1), (821, 1)]),
    (1591805393, 5, [(2, 4), (53, 1), (769, 1), (2441, 1)]),
    (2006858753, 3, [(2, 10), (797, 1), (2459, 1)]),
    (2065711807, 5, [(2, 1), (3, 2), (19, 1), (73, 1), (97, 1), (853, 1)]),
    (5314844803, 5, [(2, 1), (3, 1), (1063, 1), (833309, 1)]),
    (9555761951, 7, [(2, 1), (5, 2), (7, 2), (3900311, 1)]),
    (7894579348727, 5, [(2, 1), (7, 1), (29, 1), (25411, 1), (765211, 1)]),
    (33481264059029, 2, [(2, 2), (63409, 1), (132005173, 1)]),
    (9951597611230279, 3, [(2, 1), (3, 1), (61, 1), (787, 1), (1039, 1), (2113, 1), (15737, 1)]),
    (1460915248436556406607, 5, [(2, 1), (7, 2), (541, 1), (823, 1), (33481264059029, 1)]),
    (299835183911593856120371027, 2, [(2, 1), (3, 2), (397, 1), (5314844803, 1), (7894579348727, 1)]),
    (76934110169508044354213761075877, 2, [(2, 2), (23, 1), (2789, 1), (299835183911593856120371027, 1)]),
    (4148386731260605647525186547488842396461625774241327567978137, 3, [(2, 3), (7, 1), (11, 1), (13, 1), (809, 1), (10259, 1), (84901891, 1), (9555761951, 1), (76934110169508044354213761075877, 1)])
  ]
  exact exclude_by_list cs [(761, 4567), (769, 1591805393), (773, 6864241), (787, 9951597611230279), (797, 2006858753), (809, 4148386731260605647525186547488842396461625774241327567978137), (811, 326023), (821, 419273207), (823, 1460915248436556406607), (827, 66161), (829, 72953), (839, 26849), (853, 2065711807), (857, 6857), (859, 7215601)]
    (table_sound cs (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch9 :
    ∀ p ∈ [863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971], ¬ (2 : ℕ).Full (2^p - 1) := by
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2243, 2, [(2, 1), (19, 1), (59, 1)]),
    (3557, 2, [(2, 2), (7, 1), (127, 1)]),
    (7057, 5, [(2, 4), (3, 2), (7, 2)]),
    (7529, 3, [(2, 3), (941, 1)]),
    (7583, 5, [(2, 1), (17, 1), (223, 1)]),
    (8831, 7, [(2, 1), (5, 1), (883, 1)]),
    (9739, 3, [(2, 1), (3, 2), (541, 1)]),
    (13007, 5, [(2, 1), (7, 1), (929, 1)]),
    (13259, 6, [(2, 1), (7, 1), (947, 1)]),
    (19759, 3, [(2, 1), (3, 1), (37, 1), (89, 1)]),
    (23209, 31, [(2, 3), (3, 1), (967, 1)]),
    (26431, 3, [(2, 1), (3, 1), (5, 1), (881, 1)]),
    (28111, 3, [(2, 1), (3, 1), (5, 1), (937, 1)]),
    (35081, 3, [(2, 3), (5, 1), (877, 1)]),
    (143281, 13, [(2, 4), (3, 2), (5, 1), (199, 1)]),
    (343081, 37, [(2, 3), (3, 2), (5, 1), (953, 1)]),
    (846841, 11, [(2, 3), (3, 1), (5, 1), (7057, 1)]),
    (1170031, 11, [(2, 1), (3, 1), (5, 1), (43, 1), (907, 1)]),
    (8258911, 41, [(2, 1), (3, 1), (5, 1), (11, 1), (29, 1), (863, 1)]),
    (16173559, 3, [(2, 1), (3, 2), (887, 1), (1013, 1)]),
    (16606771, 2, [(2, 1), (3, 1), (5, 1), (73, 1), (7583, 1)]),
    (25405231, 11, [(2, 1), (3, 1), (5, 1), (846841, 1)]),
    (99640627, 2, [(2, 1), (3, 1), (16606771, 1)]),
    (295130657, 3, [(2, 5), (947, 1), (9739, 1)]),
    (523969163, 2, [(2, 1), (13259, 1), (19759, 1)]),
    (33554520197234177, 3, [(2, 9), (7, 1), (401, 1), (919, 1), (25405231, 1)]),
    (960672997887913231, 3, [(2, 1), (3, 1), (5, 1), (2243, 1), (143281, 1), (99640627, 1)]),
    (5689105493492222153983, 5, [(2, 1), (3, 2), (7, 1), (47, 1), (960672997887913231, 1)]),
    (1034677616101430443144888211, 6, [(2, 1), (5, 1), (13, 1), (1399, 1), (5689105493492222153983, 1)]),
    (699406889445619530930877504436827, 3, [(2, 1), (3, 1), (113, 1), (997, 1), (1034677616101430443144888211, 1)]),
    (23917104973173909566916321016011885041962486321502513, 3, [(2, 4), (971, 1), (1181, 1), (3557, 1), (523969163, 1), (699406889445619530930877504436827, 1)])
  ]
  exact exclude_by_list cs [(863, 8258911), (877, 35081), (881, 26431), (883, 8831), (887, 16173559), (907, 1170031), (911, 1823), (919, 33554520197234177), (929, 13007), (937, 28111), (941, 7529), (947, 295130657), (953, 343081), (967, 23209), (971, 23917104973173909566916321016011885041962486321502513)]
    (table_sound cs (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch10 :
    ∀ p ∈ [977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063], ¬ (2 : ℕ).Full (2^p - 1) := by
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2039, 7, [(2, 1), (1019, 1)]),
    (2063, 5, [(2, 1), (1031, 1)]),
    (2221, 2, [(2, 2), (3, 1), (5, 1), (37, 1)]),
    (2447, 5, [(2, 1), (1223, 1)]),
    (2693, 2, [(2, 2), (673, 1)]),
    (2713, 5, [(2, 3), (3, 1), (113, 1)]),
    (2791, 6, [(2, 1), (3, 2), (5, 1), (31, 1)]),
    (3299, 2, [(2, 1), (17, 1), (97, 1)]),
    (3623, 5, [(2, 1), (1811, 1)]),
    (4651, 3, [(2, 1), (3, 1), (5, 2), (31, 1)]),
    (6079, 17, [(2, 1), (3, 1), (1013, 1)]),
    (6781, 2, [(2, 2), (3, 1), (5, 1), (113, 1)]),
    (23629, 2, [(2, 2), (3, 1), (11, 1), (179, 1)]),
    (26183, 5, [(2, 1), (13, 1), (19, 1), (53, 1)]),
    (30161, 3, [(2, 4), (5, 1), (13, 1), (29, 1)]),
    (33569, 3, [(2, 5), (1049, 1)]),
    (39499, 2, [(2, 1), (3, 1), (29, 1), (227, 1)]),
    (40111, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (191, 1)]),
    (40841, 3, [(2, 3), (5, 1), (1021, 1)]),
    (64633, 5, [(2, 3), (3, 1), (2693, 1)]),
    (116257, 5, [(2, 5), (3, 1), (7, 1), (173, 1)]),
    (163109, 2, [(2, 2), (11, 2), (337, 1)]),
    (165901, 6, [(2, 2), (3, 1), (5, 2), (7, 1), (79, 1)]),
    (196271, 11, [(2, 1), (5, 1), (19, 1), (1033, 1)]),
    (197371, 2, [(2, 1), (3, 3), (5, 1), (17, 1), (43, 1)]),
    (255023, 5, [(2, 1), (47, 1), (2713, 1)]),
    (297793, 5, [(2, 6), (3, 2), (11, 1), (47, 1)]),
    (387799, 3, [(2, 1), (3, 1), (64633, 1)]),
    (510047, 5, [(2, 1), (255023, 1)]),
    (867577, 5, [(2, 3), (3, 1), (37, 1), (977, 1)]),
    (1717297, 5, [(2, 4), (3, 1), (7, 1), (19, 1), (269, 1)]),
    (3454817, 3, [(2, 5), (107, 1), (1009, 1)]),
    (3575503, 5, [(2, 1), (3, 5), (7, 1), (1051, 1)]),
    (4230631, 3, [(2, 1), (3, 5), (5, 1), (1741, 1)]),
    (5080711, 11, [(2, 1), (3, 1), (5, 1), (163, 1), (1039, 1)]),
    (23175517, 5, [(2, 2), (3, 1), (7, 1), (13, 1), (19, 1), (1117, 1)]),
    (26841407, 5, [(2, 1), (67, 1), (383, 1), (523, 1)]),
    (66758819, 2, [(2, 1), (7, 1), (19, 1), (113, 1), (2221, 1)]),
    (94231769, 3, [(2, 3), (71, 1), (165901, 1)]),
    (133585619, 2, [(2, 1), (19, 1), (89, 1), (39499, 1)]),
    (162099983, 5, [(2, 1), (11, 1), (19, 1), (387799, 1)]),
    (267171239, 11, [(2, 1), (133585619, 1)]),
    (669298547, 5, [(2, 1), (7, 2), (2447, 1), (2791, 1)]),
    (1485761479, 3, [(2, 1), (3, 1), (17, 1), (71, 1), (193, 1), (1063, 1)]),
    (4866057991, 3, [(2, 1), (3, 5), (5, 1), (607, 1), (3299, 1)]),
    (8218291649, 3, [(2, 6), (7, 1), (107, 1), (173, 1), (991, 1)]),
    (16534198267, 5, [(2, 1), (3, 1), (17, 1), (162099983, 1)]),
    (28918648327, 5, [(2, 1), (3, 1), (41, 1), (71, 1), (457, 1), (3623, 1)]),
    (56221077949, 6, [(2, 2), (3, 1), (7, 1), (669298547, 1)]),
    (287783822527, 3, [(2, 1), (3, 1), (509, 1), (94231769, 1)]),
    (13914976883363, 2, [(2, 1), (41, 1), (40111, 1), (4230631, 1)]),
    (48411962849279, 14, [(2, 1), (7, 2), (43, 2), (267171239, 1)]),
    (55987655246681, 3, [(2, 3), (5, 1), (61, 1), (116257, 1), (197371, 1)]),
    (2130134834354231, 11, [(2, 1), (5, 1), (11, 2), (509, 1), (6781, 1), (510047, 1)]),
    (4001057501388589, 2, [(2, 2), (3, 3), (53, 1), (30161, 1), (23175517, 1)]),
    (5879064877797191, 11, [(2, 1), (5, 1), (31, 2), (37, 1), (16534198267, 1)]),
    (11618871083826961, 14, [(2, 4), (3, 1), (5, 1), (48411962849279, 1)]),
    (48012690016663069, 6, [(2, 2), (3, 1), (4001057501388589, 1)]),
    (458508190159172051, 2, [(2, 1), (5, 2), (163109, 1), (56221077949, 1)]),
    (1630629574772683031, 7, [(2, 1), (5, 1), (7, 1), (13, 1), (26841407, 1), (66758819, 1)]),
    (9996742032638113009, 7, [(2, 4), (3, 3), (1663, 1), (13914976883363, 1)]),
    (86422842029993524201, 7, [(2, 3), (3, 2), (5, 2), (48012690016663069, 1)]),
    (301506354759935594519, 17, [(2, 1), (103, 1), (1933, 1), (26183, 1), (28918648327, 1)]),
    (11242278734890867815803, 5, [(2, 1), (7, 1), (607, 1), (23629, 1), (55987655246681, 1)]),
    (26938574556855043656546913, 5, [(2, 5), (3, 1), (37, 1), (4651, 1), (1630629574772683031, 1)]),
    (2529525775497982176167486255789, 2, [(2, 2), (13, 1), (4866057991, 1), (9996742032638113009, 1)]),
    (2082447630935904163752147118308313, 5, [(2, 3), (3, 1), (287783822527, 1), (301506354759935594519, 1)]),
    (2096556319832504094682279926896596311007, 3, [(2, 1), (3, 1), (107, 1), (613, 1), (11618871083826961, 1), (458508190159172051, 1)]),
    (1808226257914551209964473260866417929207023, 3, [(2, 1), (3, 1), (11, 1), (37, 1), (983, 1), (297793, 1), (2529525775497982176167486255789, 1)]),
    (1909048702221034719050351198721603841069020040661, 2, [(2, 2), (5, 1), (41, 1), (86422842029993524201, 1), (26938574556855043656546913, 1)]),
    (84032505774365506263158359065327557876176124149815899, 2, [(2, 1), (13, 1), (1693, 1), (1909048702221034719050351198721603841069020040661, 1)]),
    (167560816514084819488737767976263150405095191554732902607, 5, [(2, 1), (997, 1), (84032505774365506263158359065327557876176124149815899, 1)]),
    (113382740713189708770977555625503236436481111748875743652757880942902361172061775595195662710371631, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (11242278734890867815803, 1), (2082447630935904163752147118308313, 1), (2096556319832504094682279926896596311007, 1)]),
    (46817226351072265620777670675006972301618979214252832875068976303839400413682313921168154465151768472420980044715745858522803980473207943564433, 7, [(2, 4), (3, 1), (13, 1), (29, 1), (1061, 1), (1717297, 1), (2130134834354231, 1), (5879064877797191, 1), (113382740713189708770977555625503236436481111748875743652757880942902361172061775595195662710371631, 1)])
  ]
  exact exclude_by_list cs [(977, 867577), (983, 1808226257914551209964473260866417929207023), (991, 8218291649), (997, 167560816514084819488737767976263150405095191554732902607), (1009, 3454817), (1013, 6079), (1019, 2039), (1021, 40841), (1031, 2063), (1033, 196271), (1039, 5080711), (1049, 33569), (1051, 3575503), (1061, 46817226351072265620777670675006972301618979214252832875068976303839400413682313921168154465151768472420980044715745858522803980473207943564433), (1063, 1485761479)]
    (table_sound cs (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch11 :
    ∀ p ∈ [1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181], ¬ (2 : ℕ).Full (2^p - 1) := by
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2207, 5, [(2, 1), (1103, 1)]),
    (6263, 5, [(2, 1), (31, 1), (101, 1)]),
    (7789, 2, [(2, 2), (3, 1), (11, 1), (59, 1)]),
    (9547, 2, [(2, 1), (3, 1), (37, 1), (43, 1)]),
    (11489, 3, [(2, 5), (359, 1)]),
    (12613, 2, [(2, 2), (3, 1), (1051, 1)]),
    (33871, 15, [(2, 1), (3, 1), (5, 1), (1129, 1)]),
    (43721, 3, [(2, 3), (5, 1), (1093, 1)]),
    (53617, 5, [(2, 4), (3, 1), (1117, 1)]),
    (87281, 3, [(2, 4), (5, 1), (1091, 1)]),
    (92227, 3, [(2, 1), (3, 1), (19, 1), (809, 1)]),
    (145861, 2, [(2, 2), (3, 1), (5, 1), (11, 1), (13, 1), (17, 1)]),
    (201809, 3, [(2, 4), (12613, 1)]),
    (267497, 3, [(2, 3), (29, 1), (1153, 1)]),
    (723491, 6, [(2, 1), (5, 1), (71, 1), (1019, 1)]),
    (980719, 3, [(2, 1), (3, 1), (149, 1), (1097, 1)]),
    (4742897, 3, [(2, 4), (251, 1), (1181, 1)]),
    (7589053, 7, [(2, 2), (3, 4), (59, 1), (397, 1)]),
    (10722169, 7, [(2, 3), (3, 2), (137, 1), (1087, 1)]),
    (12370156391, 23, [(2, 1), (5, 1), (163, 1), (7589053, 1)]),
    (153606920351, 11, [(2, 1), (5, 2), (13, 1), (1171, 1), (201809, 1)]),
    (284278475807, 5, [(2, 1), (13, 1), (103, 1), (1151, 1), (92227, 1)]),
    (848181715001, 3, [(2, 3), (5, 4), (1163, 1), (145861, 1)]),
    (30963501968569, 17, [(2, 3), (3, 1), (13, 1), (1109, 1), (7789, 1), (11489, 1)]),
    (17481727674576239, 7, [(2, 1), (661, 1), (1069, 1), (12370156391, 1)]),
    (777288435261989969, 3, [(2, 4), (1123, 1), (6263, 1), (9547, 1), (723491, 1)])
  ]
  exact exclude_by_list cs [(1069, 17481727674576239), (1087, 10722169), (1091, 87281), (1093, 43721), (1097, 980719), (1103, 2207), (1109, 30963501968569), (1117, 53617), (1123, 777288435261989969), (1129, 33871), (1151, 284278475807), (1153, 267497), (1163, 848181715001), (1171, 153606920351), (1181, 4742897)]
    (table_sound cs (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch12 :
    ∀ p ∈ [1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231], ¬ (2 : ℕ).Full (2^p - 1) := by
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2447, 5, [(2, 1), (1223, 1)]),
    (36871, 15, [(2, 1), (3, 1), (5, 1), (1229, 1)]),
    (57649, 13, [(2, 4), (3, 1), (1201, 1)]),
    (121687, 5, [(2, 1), (3, 1), (17, 1), (1193, 1)]),
    (256393, 13, [(2, 3), (3, 3), (1187, 1)]),
    (327511, 3, [(2, 1), (3, 3), (5, 1), (1213, 1)]),
    (531793, 5, [(2, 4), (3, 3), (1231, 1)]),
    (1045741327, 5, [(2, 1), (3, 1), (7, 1), (41, 1), (499, 1), (1217, 1)])
  ]
  exact exclude_by_list cs [(1187, 256393), (1193, 121687), (1201, 57649), (1213, 327511), (1217, 1045741327), (1223, 2447), (1229, 36871), (1231, 531793)]
    (table_sound cs (by decide +kernel)) (by decide +kernel)

lemma append_excluded {xs ys : List ℕ}
    (hx : ∀ p ∈ xs, ¬ (2 : ℕ).Full (2^p - 1))
    (hy : ∀ p ∈ ys, ¬ (2 : ℕ).Full (2^p - 1)) :
    ∀ p ∈ xs ++ ys, ¬ (2 : ℕ).Full (2^p - 1) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (hx p) (hy p)

lemma exclude_all_of_cover {L : List ℕ}
    (he : ∀ p ∈ L, ¬ (2 : ℕ).Full (2^p - 1))
    (hc : (List.range 1232).all (fun p => !(if p < 45 then decide (Nat.Prime p) else decide (p < 2000 ∧ Nat.gcd p (Nat.factorial 44) = 1)) || L.contains p) = true)
    {p : ℕ} (hp : p.Prime) (hle : p ≤ 1231) : ¬ (2 : ℕ).Full (2^p - 1) := by
  have h := List.all_eq_true.mp hc p (List.mem_range.mpr (by omega))
  have hs : (if p < 45 then decide (Nat.Prime p) else decide (p < 2000 ∧ Nat.gcd p (Nat.factorial 44) = 1)) = true := smallPrime_iff.mpr ⟨by omega, hp⟩
  simp only [hs, Bool.not_true, Bool.false_or] at h
  exact he p (List.contains_iff_mem.mp h)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem mersenne_1231 {p : ℕ} (hp : p.Prime) (hle : p ≤ 1231) :
    ¬ (2 : ℕ).Full (2^p - 1) := by
  have hs0 := prime_exponents
  have hs1 := append_excluded hs0 batch0
  have hs2 := append_excluded hs1 batch1
  have hs3 := append_excluded hs2 batch2
  have hs4 := append_excluded hs3 batch3
  have hs5 := append_excluded hs4 batch4
  have hs6 := append_excluded hs5 batch5
  have hs7 := append_excluded hs6 batch6
  have hs8 := append_excluded hs7 batch7
  have hs9 := append_excluded hs8 batch8
  have hs10 := append_excluded hs9 batch9
  have hs11 := append_excluded hs10 batch10
  have hs12 := append_excluded hs11 batch11
  have hs13 := append_excluded hs12 batch12
  exact exclude_all_of_cover hs13 (by decide +kernel) hp hle


/-- Every successful exponent above one for base two already gives a
successful prime exponent above 1231. -/
theorem prime_seed_two {m : ℕ} (hm : 1 < m) (hf : (2 : ℕ).Full (2 ^ m - 1)) :
    ∃ p : ℕ, p.Prime ∧ 1231 < p ∧ p ∣ m ∧ (2 : ℕ).Full (2 ^ p - 1) := by
  have hne := Nat.nonempty_primeFactors.mpr hm
  let p := m.primeFactors.max' hne
  have hmem : p ∈ m.primeFactors := Finset.max'_mem _ _
  obtain ⟨hp, hpm, hm0⟩ := Nat.mem_primeFactors.mp hmem
  have hfp : (2 : ℕ).Full (2 ^ p - 1) := by
    intro q hqmem
    obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hqmem
    by_contra hn
    have hqm := force_factor (by decide : 1 < (2:ℕ)) (by omega) hf hpm hq hd hn
    have hle : q ≤ p := Finset.le_max' _ _ (hq.mem_primeFactors hqm hm0)
    exact hq.not_dvd_one (no_smaller_prime (by decide : 1 ≤ 2) hp hq hle hd)
  exact ⟨p, hp, lt_of_not_ge (fun hb => mersenne_1231 hp hb hfp), hpm, hfp⟩

/-- Each row consists of a fresh prime p and a divisor d of the product
so far. A simple factor p of 2^d - 1 forces multiplication by p.
The residue function is a parameter so certificates can use binary powering. -/
lemma chain_dvd {m : ℕ} (hm : 0 < m) (hf : (2 : ℕ).Full (2 ^ m - 1))
    (res : ℕ → ℕ → ℕ) (hr : ∀ a d : ℕ, res a d = 2 ^ d % a)
    (primes : List ℕ) (hp : ∀ p ∈ primes, p.Prime) (s : ℕ) (hs : s ∣ m)
    (rows : List (ℕ × ℕ))
    (ht : rows.foldr (fun row (tail : ℕ → Bool) t =>
      let p := row.1
      let d := row.2
      (decide (d ∣ t ∧ ¬ p ∣ t) &&
          ((if p < 45 then decide p.Prime else decide (p < 2000 ∧ p.gcd (Nat.factorial 44) = 1))
            || primes.contains p)) &&
        ((decide (res p d = 1) && decide (res (p^2) d ≠ 1)) && tail (t*p)))
      (fun _ => true) s = true) :
    s * (rows.map Prod.fst).prod ∣ m := by
  have hres {a d : ℕ} (ha : 1 < a) : res a d = 1 ↔ a ∣ 2^d - 1 := by
    rw [hr, ← Nat.modEq_iff_dvd' (show 1 ≤ 2^d from Nat.succ_le_of_lt (by positivity))]
    change 2^d % a = 1 ↔ 1 % a = 2^d % a
    rw [Nat.mod_eq_of_lt ha, eq_comm]
  induction rows generalizing s with
  | nil => simpa using hs
  | cons row rows ih =>
    obtain ⟨p, d⟩ := row
    simp only [List.foldr_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨hdv, hnd⟩, hpr⟩, ⟨ha, hb⟩, hrest⟩ := ht
    have hpp : p.Prime := hpr.elim (fun h => (smallPrime_iff.mp h).2)
      (fun he => hp p (List.contains_iff_mem.mp he))
    have hsq : 1 < p ^ 2 := one_lt_pow₀ hpp.one_lt (by decide)
    have hpm := force_factor (by decide : 1 < (2:ℕ)) hm hf (dvd_trans hdv hs) hpp
      ((hres hpp.one_lt).mp ha) (fun h => hb ((hres hsq).mpr h))
    have hsp := (hpp.coprime_iff_not_dvd.mpr hnd).symm.mul_dvd_of_dvd_of_dvd hs hpm
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    exact ih (s*p) hsp hrest

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem even_large {m : ℕ} (hm : 0 < m) (he : 2 ∣ m)
    (hf : (2 : ℕ).Full (2^m - 1)) : 2^4096 < m := by
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2287, 19, [(2, 1), (3, 2), (127, 1)]),
    (3049, 11, [(2, 3), (3, 1), (127, 1)]),
    (3449, 3, [(2, 3), (431, 1)]),
    (5179, 2, [(2, 1), (3, 1), (863, 1)]),
    (5419, 3, [(2, 1), (3, 2), (7, 1), (43, 1)]),
    (6199, 3, [(2, 1), (3, 1), (1033, 1)]),
    (6899, 2, [(2, 1), (3449, 1)]),
    (74771363, 2, [(2, 1), (5419, 1), (6899, 1)]),
    (890353015139663, 5, [(2, 1), (863, 1), (6899, 1), (74771363, 1)]),
    (226149665845474403, 2, [(2, 1), (127, 1), (890353015139663, 1)]),
    (17157070549032761057999, 7, [(2, 1), (7, 1), (5419, 1), (226149665845474403, 1)]),
    (9146674508677051378674078887, 5, [(2, 1), (43, 1), (6199, 1), (17157070549032761057999, 1)]),
    (6164858618848332629226329169839, 11, [(2, 1), (337, 1), (9146674508677051378674078887, 1)]),
    (28198063322612273446081229622843587, 2, [(2, 1), (2287, 1), (6164858618848332629226329169839, 1)]),
    (171951790141289643474203338240100193527, 5, [(2, 1), (3049, 1), (28198063322612273446081229622843587, 1)]),
    (2398061331235983170386317504717055551551926403, 2, [(2, 1), (2287, 1), (3049, 1), (171951790141289643474203338240100193527, 1)]),
    (74517357806826941036584430141577784208924561046823, 5, [(2, 1), (3, 1), (5179, 1), (2398061331235983170386317504717055551551926403, 1)]),
    (7197333521130186926959543769654431865603187653268446279, 7, [(2, 1), (7, 1), (6899, 1), (74517357806826941036584430141577784208924561046823, 1)]),
    (1363220543718092059323275565010023984318065919790579963, 2, [(2, 1), (3, 1), (3049, 1), (74517357806826941036584430141577784208924561046823, 1)]),
    (131668019435555639641797893722058176549344714928892956306319, 7, [(2, 1), (7, 1), (6899, 1), (1363220543718092059323275565010023984318065919790579963, 1)]),
    (2756431939397982143951663192450268496291129289816552685187, 2, [(2, 1), (3, 1), (337, 1), (1363220543718092059323275565010023984318065919790579963, 1)]),
    (19013867517967280828978572701521952087416209841154580422419927, 5, [(2, 1), (3449, 1), (2756431939397982143951663192450268496291129289816552685187, 1)]),
    (69446363805828804303446312806474986935791489321092036462329075894363, 2, [(2, 1), (337, 1), (5419, 1), (19013867517967280828978572701521952087416209841154580422419927, 1)]),
    (1378619478257735663785920392296550658050199710742754008107979227063, 5, [(2, 1), (7, 1), (5179, 1), (19013867517967280828978572701521952087416209841154580422419927, 1)]),
    (92622221535310145230369080507390389382046051618720771259280654671171614007, 5, [(2, 1), (5419, 1), (6199, 1), (1378619478257735663785920392296550658050199710742754008107979227063, 1)]),
    (1291721171931348734461026223260210301511076373677183834799106679406647896564986883, 2, [(2, 1), (2287, 1), (3049, 1), (92622221535310145230369080507390389382046051618720771259280654671171614007, 1)]),
    (82940437325063578277401772337660872220617668557920726727103862161837871199332211497372687, 5, [(2, 1), (5179, 1), (6199, 1), (1291721171931348734461026223260210301511076373677183834799106679406647896564986883, 1)]),
    (7099535554150792173389036908559095340340431193220898366386636393328998098920438639752107261827, 2, [(2, 1), (127, 1), (337, 1), (82940437325063578277401772337660872220617668557920726727103862161837871199332211497372687, 1)]),
    (15057281941530988919869822524662926287224281240732359276555349117982087, 5, [(2, 1), (43, 1), (127, 1), (1378619478257735663785920392296550658050199710742754008107979227063, 1)]),
    (186680181511101200628546059660770960109006638822599790310733218364741914627, 2, [(2, 1), (6199, 1), (15057281941530988919869822524662926287224281240732359276555349117982087, 1)])
  ]
  let rows : List (ℕ × ℕ) := [
    (3, 2),
    (7, 6),
    (43, 42),
    (127, 42),
    (337, 42),
    (431, 86),
    (863, 862),
    (1033, 258),
    (2287, 762),
    (3049, 762),
    (3449, 862),
    (5179, 5178),
    (5419, 1806),
    (6199, 6198),
    (6899, 6898),
    (74771363, 74771362),
    (890353015139663, 890353015139662),
    (226149665845474403, 226149665845474402),
    (17157070549032761057999, 17157070549032761057998),
    (9146674508677051378674078887, 9146674508677051378674078886),
    (6164858618848332629226329169839, 6164858618848332629226329169838),
    (28198063322612273446081229622843587, 28198063322612273446081229622843586),
    (171951790141289643474203338240100193527, 171951790141289643474203338240100193526),
    (2398061331235983170386317504717055551551926403, 2398061331235983170386317504717055551551926402),
    (74517357806826941036584430141577784208924561046823, 74517357806826941036584430141577784208924561046822),
    (7197333521130186926959543769654431865603187653268446279, 7197333521130186926959543769654431865603187653268446278),
    (1363220543718092059323275565010023984318065919790579963, 1363220543718092059323275565010023984318065919790579962),
    (131668019435555639641797893722058176549344714928892956306319, 131668019435555639641797893722058176549344714928892956306318),
    (2756431939397982143951663192450268496291129289816552685187, 2756431939397982143951663192450268496291129289816552685186),
    (19013867517967280828978572701521952087416209841154580422419927, 19013867517967280828978572701521952087416209841154580422419926),
    (69446363805828804303446312806474986935791489321092036462329075894363, 69446363805828804303446312806474986935791489321092036462329075894362),
    (1378619478257735663785920392296550658050199710742754008107979227063, 1378619478257735663785920392296550658050199710742754008107979227062),
    (92622221535310145230369080507390389382046051618720771259280654671171614007, 92622221535310145230369080507390389382046051618720771259280654671171614006),
    (1291721171931348734461026223260210301511076373677183834799106679406647896564986883, 1291721171931348734461026223260210301511076373677183834799106679406647896564986882),
    (82940437325063578277401772337660872220617668557920726727103862161837871199332211497372687, 82940437325063578277401772337660872220617668557920726727103862161837871199332211497372686),
    (7099535554150792173389036908559095340340431193220898366386636393328998098920438639752107261827, 7099535554150792173389036908559095340340431193220898366386636393328998098920438639752107261826),
    (15057281941530988919869822524662926287224281240732359276555349117982087, 15057281941530988919869822524662926287224281240732359276555349117982086),
    (186680181511101200628546059660770960109006638822599790310733218364741914627, 186680181511101200628546059660770960109006638822599790310733218364741914626)
  ]
  have hcs := table_sound cs (by decide +kernel)
  let res := fun (a d : ℕ) =>
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%a)
      (fun _ recur b j => if j = 0 then 1%a
        else if j%2 = 0 then recur (b*b%a) (j/2)
        else b * recur (b*b%a) (j/2) % a) (d.log2+1) 2 d
  have hs := chain_dvd hm hf res (fun a d => binaryPower a (d.log2+1) 2 d)
    _ hcs 2 he rows (by decide +kernel)
  exact lt_of_lt_of_le (by decide +kernel) (Nat.le_of_dvd hm hs)

/-- Even the squarefree radical of an even successful exponent exceeds
2^4096, independent of the valuations of its prime factors. -/
theorem even_radical_large {m : ℕ} (hm : 0 < m) (he : 2 ∣ m)
    (hf : (2 : ℕ).Full (2^m - 1)) : 2^4096 < radical m := by
  have h2 : 2 ∣ radical m := Nat.dvd_of_mem_primeFactors (by
    rw [Nat.primeFactors_radical]; exact Nat.prime_two.mem_primeFactors he hm.ne')
  apply even_large (Nat.radical_pos _) h2
  apply power_descent (by decide : 1 < (2:ℕ)) hm hf radical_dvd_self
  intro p hp hd
  exact Nat.dvd_of_mem_primeFactors (by rw [Nat.primeFactors_radical]
                                        exact hp.mem_primeFactors hd hm.ne')

section Endpoints

open OMA.R_Erdos366_erdos_366_R1_H1_R1 (twist_endpoint_reconstruction
  twist_squarefree_mul_sq_full_iff)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/OeisA119591.conjecture.R1.H2.R1.lean#L38-L60 (via LTS Wiki)
lemma exists_primitive_base_pow :
    ∀ n : ℕ, 2 ≤ n → ∃ b a : ℕ, 2 ≤ b ∧ 1 ≤ a ∧ n = b ^ a ∧ ∀ c d : ℕ, 2 ≤ d → b ≠ c ^ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hprim : ∀ c d : ℕ, 2 ≤ d → n ≠ c ^ d
    · exact ⟨n, 1, hn, le_rfl, (pow_one n).symm, hprim⟩
    · push Not at hprim
      rcases hprim with ⟨c, d, hd, rfl⟩
      have hc2 : 2 ≤ c := by
        by_contra hlt
        interval_cases c
        · rw [zero_pow (by omega : d ≠ 0)] at hn
          omega
        · rw [one_pow] at hn
          omega
      have hlt : c < c ^ d := by
        calc
          c = c ^ 1 := (pow_one c).symm
          _ < c ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
      obtain ⟨b, a', hb, ha', rfl, hbprim⟩ := ih c hlt hc2
      exact ⟨b, a' * d, hb, Nat.mul_pos ha' (by omega), (pow_mul b a' d).symm, hbprim⟩

lemma upper_iff {x m : ℕ} (hx : 1 < x) (hm : 0 < m) :
    (3 : ℕ).Full (x ^ m) ↔ ∀ p ∈ x.primeFactors, 3 ≤ m * x.factorization p := by
  have hx0 : x ≠ 0 := by omega
  have he (p : ℕ) : (x ^ m).factorization p = m * x.factorization p := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  constructor
  · intro hf p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    rw [← he]
    exact (hpp.pow_dvd_iff_le_factorization (pow_ne_zero _ hx0)).mp
      (hf p (hpp.mem_primeFactors (dvd_pow hd hm.ne') (pow_ne_zero _ hx0)))
  · intro hf p hp
    obtain ⟨hpp, hd, hp0⟩ := Nat.mem_primeFactors.mp hp
    rw [hpp.pow_dvd_iff_le_factorization hp0, he]
    exact hf p (hpp.mem_primeFactors (hpp.dvd_of_dvd_pow hd) hx0)

lemma large_seed {x s : ℕ} (hs : 3 ≤ s) :
    ∀ p ∈ x.primeFactors, 3 ≤ s * x.factorization p := by
  intro p hp
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact hs.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hp))

lemma select_seed {x m : ℕ} (hx : 1 < x) (hm : 0 < m) (h : (3 : ℕ).Full (x ^ m)) :
    ∃ s : ℕ, 0 < s ∧ s ∣ m ∧ (s = 1 ∨ s = 4 ∨ s.Prime) ∧
      ∀ p ∈ x.primeFactors, 3 ≤ s * x.factorization p := by
  by_cases hs : m ≤ 2
  · refine ⟨m, hm, dvd_rfl, ?_, (upper_iff hx hm).mp h⟩
    rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr Nat.prime_two)
  by_cases hall : ∀ p : ℕ, p.Prime → p ∣ m → p = 2
  · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have h2 : 2 ∣ m := (hall p hp hpm) ▸ hpm
    obtain ⟨k, hk⟩ := h2
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hq2 := hall q hq (hk ▸ dvd_mul_of_dvd_right hqk 2)
    subst q
    exact ⟨4, by decide, hk ▸ mul_dvd_mul (dvd_refl 2) hqk, Or.inr (Or.inl rfl),
      large_seed (by decide)⟩
  push Not at hall
  obtain ⟨p, hp, hd, hp2⟩ := hall
  have hp3 := hp.two_le
  exact ⟨p, hp.pos, hd, Or.inr (Or.inr hp), large_seed (by omega)⟩

/-- A witness at any height yields a bounded scan. In base two even
a constant scan suffices, by taking the largest prime of the exponent. -/
theorem search_of_witness {n : ℕ} (hn : 0 < n)
    (hf : (2 : ℕ).Full n ∧ (3 : ℕ).Full (n + 1)) : H2 := by
  obtain ⟨x, m, hx, hm, he, hprim⟩ := exists_primitive_base_pow (n + 1) (by omega)
  have hlo : (2 : ℕ).Full (x ^ m - 1) := by rw [← he, Nat.add_sub_cancel]; exact hf.1
  have hup : (3 : ℕ).Full (x ^ m) := he ▸ hf.2
  by_cases hx2 : x = 2
  · subst x
    have h3 := (upper_iff hx hm).mp hup 2
      (Nat.prime_two.mem_primeFactors dvd_rfl (by decide))
    rw [Nat.prime_two.factorization_self, mul_one] at h3
    obtain ⟨p, hp, hgt, _, hfp⟩ := prime_seed_two (by omega) hlo
    refine ⟨2, p, fun _ => p, by decide, hprim, Or.inr (Or.inr hp), large_seed (by omega),
      fun _ => ⟨hp, hgt, fun _ => rfl⟩, rfl, ?_, p, fun _ => le_rfl⟩
    intro q
    simp only [← local_test (by decide : 1 < (2:ℕ))]
    rw [if_neg]
    rintro ⟨hq, hd, hnq⟩
    exact hnq (hfp q (hq.mem_primeFactors hd
      (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp.ne_zero)).ne'))
  obtain ⟨s, hs, hsm, hform, hupper⟩ := select_seed hx hm hup
  let f := Nat.rec (motive := fun _ => ℕ) s (fun p a =>
    if p.Prime ∧ p ∣ x ^ a - 1 ∧ ¬ p ^ 2 ∣ x ^ a - 1 then a * p else a)
  have hstep (p : ℕ) : f (p + 1) =
      if p.Prime ∧ p ∣ x ^ f p - 1 ∧ ¬ p ^ 2 ∣ x ^ f p - 1 then f p * p else f p := rfl
  exact ⟨x, s, f, hx, hprim, hform, hupper, fun h => (hx2 h).elim, rfl,
    fun i => by simpa only [local_test hx] using hstep i,
    (scan_iff hx hs rfl hstep).mpr ⟨m, hm, hsm, hlo⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos366.erdos_366.R1.H1.R1.lean#L141-L171 (via LTS Wiki)
theorem search_of_twist : OMA.R_Erdos366_erdos_366_R1_H1_R1.H1 → H2 := by
  rintro ⟨b, d, _, v, hb, hd, hu, hv, ⟨q, rfl⟩, hcurve⟩
  have hq : q ≠ 0 := right_ne_zero_of_mul hu.ne'
  have hfactor : (b*q)*(b*q^2) = b*q + d^3*v^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hb.ne_zero)
    calc
      b*((b*q)*(b*q^2)) = (b*q)^3 := by ring
      _ = b*q*b + b*d^3*v^2 := by simpa only [mul_comm (b*q) b] using hcurve
      _ = b*(b*q+d^3*v^2) := by ring
  have hterm : 0 < d^3*v^2 :=
    mul_pos (pow_pos (Nat.pos_of_ne_zero hd.ne_zero) _) (pow_pos hv _)
  have hgt : 1 < b*q^2 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (b*q) h
    rw [mul_one, hfactor] at hh
    omega
  let n := b*q^2 - 1
  have hn : 0 < n := by dsimp [n]; omega
  have he : n+1 = b*q^2 := by dsimp [n]; omega
  rw [← he, Nat.mul_add, mul_one] at hfactor
  have hprod : n*(b*q) = d*(d*v)^2 := by
    calc
      n*(b*q) = (b*q)*n := by ring
      _ = d^3*v^2 := by omega
      _ = d*(d*v)^2 := by ring
  have hf : (2 : ℕ).Full (n*(b*q)) := by
    rw [hprod]
    exact (twist_squarefree_mul_sq_full_iff hd (mul_ne_zero hd.ne_zero hv.ne')).mpr
      (dvd_mul_right ..)
  obtain ⟨h₂, h₃⟩ := (twist_endpoint_reconstruction n b q hn hb hq he).mpr hf
  exact search_of_witness hn ⟨h₂, h₃⟩

end Endpoints

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_R1_H1_R1.H1 := by
  rintro hscan ⟨x, s, f, hx, _, hshape, hupper, _, h0, hstep, hb⟩
  have hs : 0 < s := by
    rcases hshape with rfl | rfl | hp
    · decide
    · decide
    · exact hp.pos
  have hstep' (p : ℕ) : f (p + 1) =
      if p.Prime ∧ p ∣ x ^ f p - 1 ∧ ¬ p ^ 2 ∣ x ^ f p - 1 then f p * p else f p := by
    simpa only [← local_test hx] using hstep p
  obtain ⟨j, hj, hd, hlo, _⟩ := hscan x s f hx hs h0 hstep' hb
  have hup : (3 : ℕ).Full (x ^ f j) := by
    apply (upper_iff hx hj).mpr
    intro p hp
    exact (hupper p hp).trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd hj hd))
  have hgt := one_lt_pow₀ hx hj.ne'
  apply OMA.R_Erdos366_erdos_366_R1_H1_R1.twist_point_of_witness (Nat.sub_pos_of_lt hgt)
  refine ⟨hlo, ?_⟩
  rwa [Nat.sub_add_cancel hgt.le]

/-- The sole remaining search statement is lossless. -/
theorem search_iff_twist : H2 ↔ OMA.R_Erdos366_erdos_366_R1_H1_R1.H1 :=
  ⟨main bounded_scan, search_of_twist⟩

end OMA.R_Erdos366_erdos_366_R1_H1_R1_H1_R1
