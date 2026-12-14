import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib.Tactic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
For the supplier branch with r equal to 3 modulo 4, the square case has a direct
shift bound of z for every prime base z at least 1577. The small square cases
are reduced to a forced-factor classification and three fixed interval bounds.
The remaining exponent is at least three, and even at a large base.

The large-square proof is the relevant part of #68996. Its path estimates
use @adammcarter's reduction for the unitary balance and @ubuwaits's
PrimeSquare.lean at revision 7f823682d6ffe00120e993b4d8da86dfc66c136d.
-/
namespace SingleCoreProduct

-- Section 1. Telescoping bounds.

theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

-- new: the child function that ignores the exceptional primes (the set N).
theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

-- new: product of x / (x - c) over x = v * z^j with distinct exponents j ≥ i.
theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]

-- new: for a fixed odd part u, the numbers 2^k * u - 1 at least double.
theorem fiber_bound {u : ℕ} (hu : 3 ≤ u) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (u : ℚ) / ((u : ℚ) - 2) := by
  obtain ⟨a, ha⟩ : ∃ a, a + 1 = 2 * u := ⟨2 * u - 1, by omega⟩
  have htb := tail_bound Q.card Q a rfl (by omega)
    (fun q hq => by
      obtain ⟨k, hk, he⟩ := hQ q hq
      have h2k : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
        simpa using this
      have : 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ h2k
      omega)
    (fun q hq q' hq' hlt => by
      obtain ⟨k, hk, he⟩ := hQ q hq
      obtain ⟨k', hk', he'⟩ := hQ q' hq'
      have hkk : k < k' := by
        by_contra hcon
        have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
      have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 1) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      rw [pow_succ] at this
      linarith)
  refine htb.trans ?_
  have haq : (a : ℚ) + 1 = 2 * (u : ℚ) := by exact_mod_cast ha
  have huq : (3 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
  have e : (a : ℚ) = 2 * (u : ℚ) - 1 := by linarith
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

-- new: product of u / (u - c) over distinct numbers u > 1 all of whose primes lie in N.
theorem smooth_bound : ∀ (N : Finset ℕ) (c : ℕ), (∀ z ∈ N, z.Prime ∧ c + N.card + 1 ≤ z) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - (c : ℚ))) ≤
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - (c : ℚ) - (N.card : ℚ))) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro c _ U hU
    have hUe : U = ∅ := by
      by_contra hne
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨h0, h1, hr⟩ := hU u hu
      exact absurd (hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    rw [hUe]
    simp
  | insert z N0 hzN0 ih =>
    intro c hN U hU
    have hcard : (insert z N0).card = N0.card + 1 := Finset.card_insert_of_notMem hzN0
    obtain ⟨hzp, hzge⟩ := hN z (Finset.mem_insert_self z N0)
    rw [hcard] at hzge
    have hN0 : ∀ z' ∈ N0, z'.Prime ∧ (c + 1) + N0.card + 1 ≤ z' := fun z' h' => by
      obtain ⟨h1, h2⟩ := hN z' (Finset.mem_insert_of_mem h')
      rw [hcard] at h2
      exact ⟨h1, by omega⟩
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, h1, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    have hvge : ∀ v : ℕ, v ≠ 0 → v ≠ 1 → (∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0) → c + 2 ≤ v :=
      fun v hv0 hv1 hvr => by
        have hmem := hvr _ (Nat.minFac_prime hv1) (Nat.minFac_dvd v)
        have h1 := (hN0 _ hmem).2
        have h2 := Nat.minFac_le (Nat.pos_of_ne_zero hv0)
        omega
    have hz1 : c + 1 ≤ z := by omega
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hVmem : ∀ v ∈ V, ∃ u0 ∈ U, u0 / z ^ u0.factorization z = v := fun v hv => by
      rw [hV] at hv
      exact Finset.mem_image.mp hv
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hfib : ∀ v ∈ V,
        ∏ u ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ((u : ℚ) / ((u : ℚ) - (c : ℚ))) ≤
        if v = 1 then (z : ℚ) / ((z : ℚ) - ((c : ℚ) + 1))
        else (v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1)) := by
      intro v hv
      obtain ⟨u0, hu0, hv0⟩ := hVmem v hv
      have hv0' : v ≠ 0 := hv0 ▸ (hφ u0 hu0).1
      have hvr : ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := hv0 ▸ (hφ u0 hu0).2
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∏ u ∈ U.filter (fun u => u / z ^ u.factorization z = v),
            ((u : ℚ) / ((u : ℚ) - (c : ℚ))) =
          ∏ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z),
            (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) := by
        rw [Finset.prod_image hinj]
        refine Finset.prod_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (v : ℚ) * (z : ℚ) ^ u.factorization z := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]; ring
        rw [e2]
      rw [hrew]
      by_cases hv1 : v = 1
      · rw [if_pos hv1]
        have h := geom_bound (v := v) hz1 _
          ((U.filter (fun u => u / z ^ u.factorization z = v)).image (fun u => u.factorization z))
          1 rfl (by rw [hv1, one_mul, pow_one]; omega)
          (fun j hj => by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
            by_contra hlt
            have hj0 : u.factorization z = 0 := by omega
            have e1 := hmul u
            rw [(Finset.mem_filter.mp hu).2, hj0, pow_zero, one_mul, hv1] at e1
            exact (hU u (Finset.mem_filter.mp hu).1).2.1 e1.symm)
        rw [pow_one] at h
        rw [hv1, Nat.cast_one, one_mul] at h
        simpa [hv1] using h
      · rw [if_neg hv1]
        have h := geom_bound (v := v) hz1 _
          ((U.filter (fun u => u / z ^ u.factorization z = v)).image (fun u => u.factorization z))
          0 rfl (by rw [pow_zero, mul_one]; exact hvge v hv0' hv1 hvr) (fun j _ => Nat.zero_le j)
        rw [pow_zero, mul_one] at h
        exact h
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    have hcq : (0 : ℚ) ≤ c := Nat.cast_nonneg c
    have hsq : (0 : ℚ) ≤ (N0.card : ℚ) := Nat.cast_nonneg _
    have hzq : (c : ℚ) + (N0.card : ℚ) + 2 ≤ z := by
      exact_mod_cast (by omega : c + N0.card + 2 ≤ z)
    have hA1 : (1 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - ((c : ℚ) + 1)) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hV' : ∀ v ∈ V.erase 1,
        v ≠ 0 ∧ v ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hv
      obtain ⟨u0, hu0, rfl⟩ := hVmem v hmem
      exact ⟨(hφ u0 hu0).1, hne, (hφ u0 hu0).2⟩
    have hIH := ih (c + 1) hN0 _ hV'
    push_cast at hIH
    have hT0 : ∀ v : ℕ, v ∈ V.erase 1 → (0 : ℚ) ≤ (v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1)) :=
      fun v hv => by
        obtain ⟨h0, h1, hr⟩ := hV' v hv
        have hge : (c : ℚ) + 2 ≤ v := by exact_mod_cast hvge v h0 h1 hr
        exact div_nonneg (by linarith) (by linarith)
    have hstep1 : ∏ v ∈ V,
        (if v = 1 then (z : ℚ) / ((z : ℚ) - ((c : ℚ) + 1))
          else (v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) ≤
        (z : ℚ) / ((z : ℚ) - ((c : ℚ) + 1)) *
          ∏ v ∈ V.erase 1, ((v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) := by
      by_cases h1 : 1 ∈ V
      · rw [← Finset.mul_prod_erase _ _ h1, if_pos rfl]
        refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.prod_congr rfl fun v hv => ?_))
          (by linarith)
        exact if_neg (Finset.ne_of_mem_erase hv)
      · rw [Finset.erase_eq_of_notMem h1]
        have e : ∏ v ∈ V,
            (if v = 1 then (z : ℚ) / ((z : ℚ) - ((c : ℚ) + 1))
              else (v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) =
            ∏ v ∈ V, ((v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) :=
          Finset.prod_congr rfl fun v hv => if_neg (fun h : v = 1 => h1 (h ▸ hv))
        rw [e]
        have hnn : (0 : ℚ) ≤ ∏ v ∈ V, ((v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) :=
          Finset.prod_nonneg fun v hv => hT0 v (by rw [Finset.erase_eq_of_notMem h1]; exact hv)
        calc ∏ v ∈ V, ((v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1)))
            = 1 * ∏ v ∈ V, ((v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) := (one_mul _).symm
          _ ≤ (z : ℚ) / ((z : ℚ) - ((c : ℚ) + 1)) *
              ∏ v ∈ V, ((v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) :=
            mul_le_mul_of_nonneg_right hA1 hnn
    have hzA : (z : ℚ) / ((z : ℚ) - ((c : ℚ) + 1)) ≤
        (z : ℚ) / ((z : ℚ) - (c : ℚ) - ((N0.card : ℚ) + 1)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hIH' : ∏ v ∈ V.erase 1, ((v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) ≤
        ∏ z' ∈ N0, ((z' : ℚ) / ((z' : ℚ) - (c : ℚ) - ((N0.card : ℚ) + 1))) := by
      refine hIH.trans (le_of_eq (Finset.prod_congr rfl fun z' _ => ?_))
      congr 1
      ring
    rw [Finset.prod_insert hzN0, hcard]
    push_cast
    refine (Finset.prod_le_prod (fun v _ => Finset.prod_nonneg fun u hu => ?_) hfib).trans
      (hstep1.trans (mul_le_mul hzA hIH' (Finset.prod_nonneg hT0) (by linarith [hA1.trans hzA])))
    obtain ⟨h0, h1, hr⟩ := hU u (Finset.mem_filter.mp hu).1
    have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    have h2 := (hN _ hmem).2
    have h3 := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    have hge : (c : ℚ) + 1 ≤ u := by exact_mod_cast (by omega : c + 1 ≤ u)
    exact div_nonneg (by linarith) (by linarith)

-- new: the N-leaves (primes q with q + 1 = 2^k * u, u > 1 a product of primes of N) have bounded
-- total weight, independently of how many there are and of the exponents.
theorem nleaf_bound {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ N.card + 3 ≤ z) (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have h3 : ∀ u ∈ L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2), 3 ≤ u ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    refine ⟨by omega, h0, hne1, fun r hr hrd => ?_⟩
    exact hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
  refine (Finset.prod_le_prod (g := fun u : ℕ => (u : ℚ) / ((u : ℚ) - 2))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber_bound (h3 u hu').1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨_, hk, by rw [← hqu]; exact he⟩)
  · have h := smooth_bound N 2 (fun z hz => ⟨(hN z hz).1, by have := (hN z hz).2; omega⟩)
      (L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2)) (fun u hu' => (h3 u hu').2)
    push_cast at h
    exact h
-- The Mersenne leaves: weights at 3, 7, 31, 127 and the tail from 8191 on.
theorem mersenne_bound (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤ 2048 / 2047 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 8191), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity

-- Section 2. Structure of the balance equation (E) with a kernel K supported on N.

theorem K_pos {K : ℕ} {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) : 0 < K := by
  rcases Nat.eq_zero_or_pos K with h | h
  · have := (hN 2 (hK 2 Nat.prime_two (h ▸ dvd_zero 2))).2.1
    omega
  · exact h

theorem small_notMem {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) {c : ℕ}
    (hc : c < 128) : c ∉ N := fun h => by
  have := (hN c h).2.1
  omega

theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

-- Every odd prime c outside N has exactly one source on the left of (E).
theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h

theorem S_abund {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK0 : 0 < K) (hKK : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {A : Finset ℕ} (hA : A ⊆ P) : ∏ p ∈ A, (p + 1) < 2 * ∏ p ∈ A, p := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  rw [← Finset.prod_sdiff hA, ← Finset.prod_sdiff hA (f := fun p => p)] at E
  have hle : ∏ p ∈ P \ A, p ≤ ∏ p ∈ P \ A, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have hYD : 0 < ∏ p ∈ P \ A, p :=
    Finset.prod_pos fun p hp => hpos p (Finset.mem_sdiff.mp hp).1
  by_contra hcon
  rw [not_lt] at hcon
  have hXA : 0 < ∏ p ∈ A, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hK'0 : 0 < K' := lt_of_lt_of_le hK0 hKK
  have h1 : 2 ^ (m + 1) * K * ((∏ p ∈ P \ A, p) * ∏ p ∈ A, p) ≤
      2 ^ m * K' * ((∏ p ∈ P \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) := by
    rw [pow_succ]
    calc 2 ^ m * 2 * K * ((∏ p ∈ P \ A, p) * ∏ p ∈ A, p)
        = 2 ^ m * K * ((∏ p ∈ P \ A, p) * (2 * ∏ p ∈ A, p)) := by ring
      _ ≤ 2 ^ m * K' * ((∏ p ∈ P \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hKK) (Nat.mul_le_mul hle hcon)
  have h2 : 2 ^ m * K' * ((∏ p ∈ P \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) <
      (2 ^ m + 1) * K' * ((∏ p ∈ P \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hK'0)
      (Nat.mul_pos (lt_of_lt_of_le hYD hle) hXA)
  omega

-- Section 3. The master inequality.

theorem master {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 10 ≤ m)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hfin : 1025 / 1024 * (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) * (2101 / 2097) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_bound (fun z hz => ⟨(hN z hz).1, (hN z hz).2.2⟩) _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    refine ⟨?_, hne, hleaf q hqL⟩
    rcases hqP.1.eq_two_or_odd with h | h
    · exact absurd h hqP.2
    · omega
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have h3 : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hN z hz).2.2
      exact div_nonneg (by linarith) (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hΛ0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  -- the equation over ℚ
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1025 / 1024 := by
    have h2 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 10 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1025 / 1024 * ((K' : ℚ) / K) :=
    mul_le_mul_of_nonneg_right hT hKr0
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (mul_nonneg (by norm_num) hKr0)
  have hD : (K' : ℚ) / K * (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) ≤
      2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) :=
    mul_le_mul_of_nonneg_right hKK.2 hM0
  have hfinal : (2 : ℚ) ≤
      1025 / 1024 * (2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
    calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ 1025 / 1024 * ((K' : ℚ) / K) *
          ((∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
            ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := hC
      _ = 1025 / 1024 * ((K' : ℚ) / K * (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
          ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by ring
      _ ≤ 1025 / 1024 * (2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul_of_nonneg_left hD (by norm_num)
  linarith

-- Section 4. Lower bounds for the parent of a least odd prime child; modular facts.

theorem child_cases {N c : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N) (hc : c.Prime) (hc2 : c ≠ 2)
    (hcN : c ∣ N) (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ N → c ≤ c') :
    (∃ i, N = c * 2 ^ i) ∨ 2 * c * c ≤ N := by
  obtain ⟨k, rfl⟩ := hcN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo
      rw [h] at h'
      exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hcq : c ≤ (k / 2 ^ k.factorization 2).minFac :=
      hmin _ hq hq2 ((hqo.trans hok).mul_left c)
    have hco : c ≤ k / 2 ^ k.factorization 2 := hcq.trans (Nat.minFac_le hopos)
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2c).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    calc 2 * c * c = c * (2 * c) := by ring
      _ ≤ c * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hco)
      _ ≤ c * k := Nat.mul_le_mul_left _ h2o

theorem R127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 127 ≤ c') : 32257 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 8 := by
      by_contra hcon
      have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

theorem R103 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 103 ≤ c') : 823 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 3 := by
      by_contra hcon
      have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

theorem R7 {p : ℕ} (hp : p.Prime) (h7 : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h13 : ¬ 13 ∣ p + 1) (h49 : ¬ 7 * 7 ∣ p + 1) (hne : p ≠ 13) : 223 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have h14 : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h14
  have hj16 : j < 16 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

theorem R13 {p : ℕ} (hp : p.Prime) (h13 : 13 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h7 : ¬ 7 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1) (h17 : ¬ 17 ∣ p + 1) (h43 : ¬ 43 ∣ p + 1)
    (h169 : ¬ 13 * 13 ∣ p + 1) (hne : p ≠ 103) : 1663 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have h26 : 26 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h26
  have hj64 : j < 64 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 26 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

theorem not_dvd_fourth_11 (x : ℕ) : ¬ 11 ∣ x ^ 4 + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) 11).mpr h
  push_cast at h'
  exact (by decide : ∀ y : ZMod 11, y ^ 4 + 1 ≠ 0) _ h'

theorem not_dvd_fourth_23 (x : ℕ) : ¬ 23 ∣ x ^ 4 + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) 23).mpr h
  push_cast at h'
  exact (by decide : ∀ y : ZMod 23, y ^ 4 + 1 ≠ 0) _ h'

theorem not_dvd_fourth_5 (x : ℕ) : ¬ 5 ∣ x ^ 4 + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) 5).mpr h
  push_cast at h'
  exact (by decide : ∀ y : ZMod 5, y ^ 4 + 1 ≠ 0) _ h'

-- Section 5. The cases with m at least 10.

theorem step_ge {c t p : ℕ} {x y : ℚ} (ht : 2 ≤ t) (hpt : t ≤ p)
    (hx : x ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hy : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ y) :
    (1 + 1 / (c : ℚ)) * x ≤ y :=
  (mul_le_mul_of_nonneg_left (hx.trans (B_anti ht hpt)) (by positivity)).trans hy

-- If no prime of P has 3 as a child, the weight of 3 is at most 4/3 and the inequality fails.
theorem case_top3 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h3 : ∀ p ∈ P, ¬ 3 ∣ p + 1) : False := by
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 := by rw [hβ]; norm_num
  have b7 : β 7 = 4 / 3 := by rw [hβ]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [hβ]; norm_num
  have b127 : β 127 = 64 / 63 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 => by
    rw [hβ, if_neg e3]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    rw [bd p e3]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3; exact absurd hd (h3 p hp)
    exact absurd (bd c e3) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

theorem case_odd {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (hodd : m % 2 = 1) : False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h3d : 3 ∣ 2 ^ m + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow 2 1 (Nat.odd_iff.mpr hodd)
    simpa using h
  exact case_top3 hP hN hK hKK E hm (S3 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h3d)

-- 4 ∣ m.  The hypothesis hres removes the one situation the method does not reach: some prime
-- of N that is 2 mod 3 divides 2 ^ m + 1, 3 is in P, and 3 does not divide K'.
theorem case_zero_mod_four {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h4 : m % 4 = 0)
    (hres : (∃ z ∈ N, z ∣ 2 ^ m + 1 ∧ z % 3 = 2) → 3 ∈ P → 3 ∣ K') : False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  obtain ⟨k, rfl⟩ : ∃ k, m = k * 4 := ⟨m / 4, by omega⟩
  have hmod : (2 ^ (k * 4) + 1) % 3 = 2 := by
    rw [mul_comm, pow_mul, Nat.add_mod, Nat.pow_mod]; norm_num
  obtain ⟨p0, hp0, hp0d, hp03⟩ := exists_prime_mod3 _ hmod
  by_cases hp0z : p0 ∈ N
  · by_cases h3P : 3 ∈ P
    · exact case_top3 hP hN hK hKK E hm
        (S7 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) (hres ⟨p0, hp0z, hp0d, hp03⟩ h3P))
    · exact case_top3 hP hN hK hKK E hm
        (fun p hp hd => h3P (S1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp hd))
  have hx : 2 ^ (k * 4) + 1 = (2 ^ k) ^ 4 + 1 := by rw [pow_mul]
  have hp02 : p0 ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self 2 (by omega))).mp hp0d
    omega
  have hp0P : p0 ∈ P := S5 p0 hp0 hp02 hp0z hp0d
  have h3d : 3 ∣ p0 + 1 := by omega
  have h3P : 3 ∈ P := S1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p0 hp0P h3d
  have hp029 : 29 ≤ p0 := by
    by_contra hlt
    have hlt' : p0 < 29 := by omega
    have h2le := hp0.two_le
    rw [hx] at hp0d
    interval_cases p0 <;> first
      | omega
      | (norm_num at hp0; done)
      | exact not_dvd_fourth_5 _ hp0d
      | exact not_dvd_fourth_11 _ hp0d
      | exact not_dvd_fourth_23 _ hp0d
      | exact S4b 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 17 hp0P (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 * (1 + 1 / (p0 : ℚ)) else
      if p = p0 then 1 + 1 / (p0 : ℚ) else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hp0q : (29 : ℚ) ≤ p0 := by exact_mod_cast hp029
  have hinv0 : 0 < 1 / (p0 : ℚ) := by positivity
  have hinv : 1 / (p0 : ℚ) ≤ 1 / 29 := one_div_le_one_div_of_le (by norm_num) hp0q
  have hp0ne3 : p0 ≠ 3 := by omega
  have b3 : β 3 = 4 / 3 * (1 + 1 / (p0 : ℚ)) := by rw [hβ, if_pos rfl]
  have bp0 : β p0 = 1 + 1 / (p0 : ℚ) := by rw [hβ, if_neg hp0ne3, if_pos rfl]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ p0 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 e0 => by
    rw [hβ, if_neg e3, if_neg e0]
  have b7 : β 7 = 4 / 3 := by rw [bd 7 (by norm_num) (by omega)]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [bd 31 (by norm_num) (by omega)]; norm_num
  have b127 : β 127 = 64 / 63 := by rw [bd 127 (by norm_num) (by omega)]; norm_num
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3
      rw [b3]
      have e1 : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
      have e2 : (((3 : ℕ) : ℚ) + 1) / (((3 : ℕ) : ℚ) - 1) = 2 := by norm_num
      rw [e1, e2]
      constructor <;> linarith
    by_cases e0 : p = p0
    · subst e0; rw [bp0]; exact ⟨le_refl _, one_add_le_B hp0.two_le⟩
    rw [bd p e3 e0]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = p0 := S2 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp p0 hp0P hd h3d
      rw [b3, bp0]; norm_num
    by_cases e0 : c = p0
    · subst e0; exact absurd hd (S3 c hp0 hp02 hp0z hp0d p hp)
    exact absurd (bd c e3 e0) hne
  · rw [b3, b7, b31, b127]
    refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩
  · rw [b3, b7, b31, b127]
    linarith

theorem case3_pre {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (h4 : m % 4 = 2) :
    5 ∈ P ∧ 3 ∈ P ∧ (∀ p ∈ P, 3 ∣ p + 1 → p = 5) ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h5d : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 2 := ⟨m / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; norm_num
  have h5 : 5 ∈ P := S5 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h5d
  have h3 : 3 ∈ P := S1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 5 h5 (by norm_num)
  exact ⟨h5, h3, fun p hp hd => S2 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 5 h5 hd (by norm_num),
    fun p hp => S3 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h5d p hp⟩

theorem case3_ii {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h4 : m % 4 = 2) (h13 : 13 ∉ P) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := case3_pre hP hN hK E h4
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (224 / 222) else if p = 127 then 128 / 127 * (32258 / 32256) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 127 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e127 => by rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      have hge : 223 ≤ p := R7 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h13 (S1 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (S4b 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun h => h13 (h ▸ hp))
      rw [b7]
      exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

theorem case3_iii {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (h103 : 103 ∉ P) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := case3_pre hP hN hK E h4
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h31 : 31 ∉ P := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h31
    have h := S_abund hP (K_pos hN hK) hKK.1 E hsub
    revert h
    decide
  have h11 : 11 ∉ P := fun h => by
    have := T3 11 h (by norm_num)
    omega
  have h17 : 17 ∉ P := fun h => by
    have := T3 17 h (by norm_num)
    omega
  have h43 : 43 ∉ P := fun h => h11 (S1 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 43 h (by norm_num))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (1664 / 1662)) else
      if p = 13 then 14 / 13 * (1664 / 1662) else if p = 31 then 1 else
      if p = 127 then 128 / 127 * (32258 / 32256) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (1664 / 1662) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 127 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e13 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      have hge : 1663 ≤ p := R13 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h17 (S1 17 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (fun h => h43 (S1 43 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (S4b 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun h => h103 (h ▸ hp))
      rw [b13]
      exact step_ge (t := 1663) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e13 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

theorem case3_iv {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (h103 : 103 ∈ P) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := case3_pre hP hN hK E h4
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h31 : 31 ∉ P := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h31
    have h := S_abund hP (K_pos hN hK) hKK.1 E hsub
    revert h
    decide
  have h127 : 127 ∉ P := by
    intro h127
    have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h103
      · exact h127
    have h := S_abund hP (K_pos hN hK) hKK.1 E hsub
    revert h
    decide
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) else
      if p = 13 then 14 / 13 * (104 / 103 * (824 / 822)) else
      if p = 103 then 104 / 103 * (824 / 822) else if p = 31 then 1 else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 822)) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (824 / 822) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e7 e13 e103 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      have hge : 823 ≤ p := R103 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b103]
      exact step_ge (t := 823) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    exact absurd (bd c e3 e5 e7 e13 e103 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

theorem big {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (hres : m % 4 = 0 → (∃ z ∈ N, z ∣ 2 ^ m + 1 ∧ z % 3 = 2) → 3 ∈ P → 3 ∣ K') :
    False := by
  have h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h with h | h | h | h
  · exact case_zero_mod_four hP hN hK hKK E hm h (hres h)
  · exact case_odd hP hN hK hKK E hm (by omega)
  · by_cases h13 : 13 ∈ P
    · have h7 : 7 ∈ P := (facts hP hK E).1 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 13 h13 (by norm_num)
      by_cases h103 : 103 ∈ P
      · exact case3_iv hP hN hK hKK E hm h h7 h13 h103
      · exact case3_iii hP hN hK hKK E hm h h7 h13 h103
    · exact case3_ii hP hN hK hKK E hm h h13
  · exact case_odd hP hN hK hKK E hm (by omega)

end SingleCoreProduct
namespace SingleCoreFermat
open SingleCoreProduct

structure Data (a c z : ℕ) (S : Finset ℕ) : Prop where
  prime : z.Prime
  threshold : 1577≤z
  square : z^2≤c
  support : ∀ q,q.Prime → q∣c → q=z
  simple : ∀ p∈S,p.Prime ∧ p≠2
  balance : (2^a+1)*(c+1)*∏ p∈S,(p+1)=2^(a+1)*c*∏ p∈S,p
  exponent : 10≤a

variable {a c z : ℕ} {S : Finset ℕ} (h : Data a c z S)
include h

lemma Ncond : ∀ q∈({z}:Finset ℕ),q.Prime ∧ 128≤q ∧ ({z}:Finset ℕ).card+3≤q := by
  intro q mem
  obtain rfl := Finset.mem_singleton.mp mem
  have := h.threshold
  exact ⟨h.prime,by omega,by simp; omega⟩

lemma Kcond : ∀ q : ℕ,q.Prime → q∣c → q∈({z}:Finset ℕ) :=
  fun _ qp qd => Finset.mem_singleton.mpr (h.support _ qp qd)

lemma ratio : c≤c+1 ∧
    ((c+1:ℕ):ℚ)/c*∏ q∈({z}:Finset ℕ),((q:ℚ)/((q:ℚ)-2-(({z}:Finset ℕ).card:ℚ))) ≤ 2101/2097 := by
  refine ⟨by omega,?_⟩
  simp only [Finset.prod_singleton,Finset.card_singleton,Nat.cast_one,Nat.cast_add]
  have zl : (1577:ℚ)≤z := by exact_mod_cast h.threshold
  have cl : (2486929:ℚ)≤c := by
    exact_mod_cast (show 2486929≤c from (Nat.pow_le_pow_left h.threshold 2).trans h.square)
  have cp : 0<(c:ℚ) := by linarith
  have zp : 0<(z:ℚ)-2-1 := by linarith
  have l : ((c:ℚ)+1)/c≤2486930/2486929 := by
    rw [div_le_div_iff₀ cp (by norm_num : (0:ℚ)<2486929)]; linarith
  have r : (z:ℚ)/((z:ℚ)-2-1)≤1577/1574 := by
    rw [div_le_div_iff₀ zp (by norm_num : (0:ℚ)<1574)]; linarith
  exact (mul_le_mul l r (div_nonneg (by positivity) zp.le) (by norm_num)).trans (by norm_num)

theorem conditions : a%4=0 ∧ z∣2^a+1 ∧ z%3=2 ∧ 3∈S ∧ ¬3∣c+1 := by
  by_contra no
  apply big h.simple (Ncond h) (Kcond h) (ratio h) h.balance h.exponent
  intro four seed three
  obtain ⟨r,rr,rd,rm⟩ := seed
  obtain rfl := Finset.mem_singleton.mp rr
  by_contra miss
  exact no ⟨four,rd,rm,three,miss⟩

theorem simple_inert_lt {p : ℕ} (ps : p∈S) (inert : p%3=2) : p<59 := by
  by_contra! lo
  obtain ⟨_,_,unique,_⟩ := facts h.simple (Kcond h) h.balance
  have zlo := h.threshold
  have d3 : 3∣p+1 := by omega
  let B (t : ℕ) : ℚ := ((t:ℚ)+1)/(t-1:ℚ)
  let β (t : ℕ) : ℚ := if t=3 then 4/3*B p else B t
  have hpq : (59:ℚ)≤p := by exact_mod_cast lo
  have bp : B p≤30/29 := by
    dsimp [B]
    rw [div_le_div_iff₀ (by linarith : 0<(p:ℚ)-1) (by norm_num : (0:ℚ)<29)]
    linarith
  have non : 1≤B p := (by dsimp [B]; rw [le_div_iff₀ (by linarith : 0<(p:ℚ)-1)]; linarith)
  have budget : ∀ t∈S,1+1/(t:ℚ)≤β t ∧ β t≤((t:ℚ)+1)/((t:ℚ)-1) := by
    intro t mem
    by_cases eq : t=3
    · subst t; simp only [β,if_pos rfl]; norm_num; constructor <;> linarith
    · simp only [β,if_neg eq,B]; exact ⟨one_add_le_B (h.simple t mem).1.two_le,le_rfl⟩
  apply master h.simple (Ncond h) (Kcond h) (ratio h) h.balance h.exponent β budget
  · intro t ts d ds link _ different
    by_cases d3eq : d=3
    · subst d
      have eq := unique 3 Nat.prime_three (by decide) (by simp; omega) t ts p ps link d3
      subst t
      have ne : p≠3 := by omega
      simp only [β,if_pos rfl,if_neg ne]
      norm_num
    · exact False.elim (different (by simp [β,d3eq,B]))
  · norm_num [β,B] at * <;> linarith
  · simp only [β,if_pos rfl]
    norm_num [B] at *
    linarith

theorem allowed_inert {p : ℕ} (ps : p∈S) (inert : p%3=2) : p∈[5,11,23,41,47] := by
  have pp := (h.simple p ps).1
  have p2 := (h.simple p ps).2
  have lt := simple_inert_lt h ps inert
  have zlo := h.threshold
  obtain ⟨prop,_,unique,_,_,sq,_,_⟩ := facts h.simple (Kcond h) h.balance
  have no9 := sq 3 Nat.prime_three (by decide) (by simp; omega) p ps
  have no29 : p≠29 := by
    rintro rfl
    have five := prop 5 (by decide) (by decide) (by simp; omega) 29 ps (by decide)
    have eq := unique 3 Nat.prime_three (by decide) (by simp; omega) 5 five 29 ps (by decide) (by decide)
    omega
  interval_cases p <;> first | decide | omega | (norm_num at pp) | exact False.elim (no9 (by decide))

end SingleCoreFermat
namespace SingleCoreFermat
open SingleCoreProduct
def F (v : ℕ) := 2^(2^v)+1

private theorem no_odd_period {p t a : ℕ} (ph : 2<p) (odd : Odd t)
    (period : (16:ZMod p)^t=1) (four : a%4=0) : ¬p∣2^a+1 := by
  intro div
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at zero
  have eq : a=4*(a/4) := by omega
  rw [eq,pow_mul] at zero
  rw [show (2:ZMod p)^4=16 by ring] at zero
  have neg : (16:ZMod p)^(a/4) = -1 := eq_neg_of_add_eq_zero_left zero
  have endp : ((16:ZMod p)^(a/4))^t=1 := by rw [←pow_mul,mul_comm,pow_mul,period,one_pow]
  rw [neg,odd.neg_one_pow] at endp
  have two : (2:ZMod p)=0 := by linear_combination -endp
  have pd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using two)
  have := Nat.le_of_dvd (by decide : 0<2) pd
  omega

variable {a c z : ℕ} {S : Finset ℕ} (h : Data a c z S)
include h

theorem seed_inert {q : ℕ} (qp : q.Prime) (q2 : q≠2) (qm : q%3=2)
    (qd : q∣2^a+1) : q=z := by
  by_contra ne
  have qs := (facts h.simple (Kcond h) h.balance).2.1 q qp q2 (by simpa using ne) qd
  have allowed := allowed_inert h qs qm
  have four := (conditions h).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact no_odd_period (t:=1) (by decide) (by decide) (by decide +kernel) four qd
  · exact no_odd_period (t:=5) (by decide) (by decide) (by decide +kernel) four qd
  · exact no_odd_period (t:=11) (by decide) (by decide) (by decide +kernel) four qd
  · exact no_odd_period (t:=5) (by decide) (by decide) (by decide +kernel) four qd
  · exact no_odd_period (t:=23) (by decide) (by decide) (by decide +kernel) four qd

theorem inert_divisor {t : ℕ} (cls : t%3=2) (div : t∣2^a+1) : z∣t := by
  obtain ⟨q,qp,qt,qm⟩ := exists_prime_mod3 t cls
  have az := h.exponent
  have q2 : q≠2 := by
    rintro rfl
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a≠0))).mp (qt.trans div))
  exact seed_inert h qp q2 qm (qt.trans div) ▸ qt

end SingleCoreFermat
namespace SingleCoreFermat
variable {a c z : ℕ} {S : Finset ℕ} (h : Data a c z S)
include h

theorem fermat_index : ∃ v : ℕ, v=a.factorization 2 ∧ 2≤v ∧ F v∣2^a+1 ∧ z∣F v := by
  let v := a.factorization 2
  let m := a/2^v
  have form : 2^v*m=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have non : a≠0 := by have := h.exponent; omega
  have low : 2≤v := Nat.prime_two.pow_dvd_iff_le_factorization non |>.mp (show 2^2∣a by
    have := (conditions h).1
    omega)
  have od : Odd m := Nat.not_even_iff_odd.mp fun he =>
    Nat.not_dvd_ordCompl Nat.prime_two non (even_iff_two_dvd.mp he)
  have div : F v∣2^a+1 := by
    have temp := od.nat_add_dvd_pow_add_pow (2^(2^v)) 1
    simpa only [F,one_pow,←pow_mul,form] using temp
  have cls : F v%3=2 := by
    have split : 2^v=2*2^(v-1) := by
      conv_lhs => rw [show v=(v-1)+1 by omega,pow_succ']
    dsimp [F]
    rw [split,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  exact ⟨v,rfl,low,div,inert_divisor h cls div⟩

theorem order_divides {v : ℕ} (hit : z∣F v) : 2^(v+1)∣z-1 := by
  letI : Fact z.Prime := ⟨h.prime⟩
  have lo := h.threshold
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  dsimp only [F] at zero
  push_cast at zero
  have power : (2:ZMod z)^(2^v) = -1 := eq_neg_of_add_eq_zero_left zero
  have minus : (-1:ZMod z)≠1 := by
    intro eq
    have two : (2:ZMod z)=0 := by linear_combination -eq
    have d : z∣2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using two)
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega
  have ord : orderOf (2:ZMod z)=2^(v+1) := orderOf_eq_prime_pow (p:=2) (n:=v)
    (by rw [power]; exact minus) (by rw [pow_succ,pow_mul,power]; ring)
  have nz : (2:ZMod z)≠0 := by
    intro eq
    rw [eq,zero_pow (by positivity : 2^v≠0)] at power
    exact one_ne_zero (neg_eq_zero.mp power.symm)
  rw [←ord]
  exact ZMod.orderOf_dvd_card_sub_one nz

end SingleCoreFermat
namespace SingleCorePrice
def env (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def supplier : ℕ → ℕ → ℚ
  | 11,3 => (112/75:ℚ)
  | 11,7 => (512/411:ℚ)
  | 11,11 => (28/25:ℚ)
  | 11,13 => (448/411:ℚ)
  | 11,31 => (256/243:ℚ)
  | 11,43 => (77/75:ℚ)
  | 11,61 => (248/243:ℚ)
  | 11,97 => (49/48:ℚ)
  | 11,103 => (416/411:ℚ)
  | 11,109 => (5511/5450:ℚ)
  | 11,127 => (16032/15875:ℚ)
  | 11,139 => (70/69:ℚ)
  | 23,3 => (80/57:ℚ)
  | 23,7 => (512/411:ℚ)
  | 23,13 => (448/411:ℚ)
  | 23,23 => (20/19:ℚ)
  | 23,31 => (256/243:ℚ)
  | 23,61 => (248/243:ℚ)
  | 23,97 => (49/48:ℚ)
  | 23,103 => (416/411:ℚ)
  | 23,127 => (16032/15875:ℚ)
  | 23,139 => (70/69:ℚ)
  | 41,3 => (112/81:ℚ)
  | 41,7 => (512/411:ℚ)
  | 41,13 => (448/411:ℚ)
  | 41,31 => (256/243:ℚ)
  | 41,41 => (28/27:ℚ)
  | 41,61 => (248/243:ℚ)
  | 41,97 => (49/48:ℚ)
  | 41,103 => (416/411:ℚ)
  | 41,127 => (16032/15875:ℚ)
  | 41,139 => (70/69:ℚ)
  | 47,3 => (512/375:ℚ)
  | 47,7 => (512/411:ℚ)
  | 47,13 => (448/411:ℚ)
  | 47,31 => (256/243:ℚ)
  | 47,47 => (128/125:ℚ)
  | 47,61 => (248/243:ℚ)
  | 47,97 => (49/48:ℚ)
  | 47,103 => (416/411:ℚ)
  | 47,127 => (16032/15875:ℚ)
  | 47,139 => (70/69:ℚ)
  | _,c => env c
def keys : List ℕ := [3,7,11,13,23,31,41,43,47,61,97,103,109,127,139]
def modes : List ℕ := [11,23,41,47]

theorem outside {r c : ℕ} (rm : r∈modes) (miss : c∉keys) : supplier r c=env c := by
  simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at rm
  rcases rm with rfl|rfl|rfl|rfl <;> unfold supplier <;> split <;> first | rfl | subst_vars; exact False.elim (miss (by decide))

theorem bounds : ∀ r∈modes,∀ c∈keys,1+1/(c:ℚ)≤ supplier r c ∧ supplier r c≤env c := by decide +kernel

theorem core_edge : ∀ r∈modes,(1+1/(3:ℚ))*supplier r r≤ supplier r 3 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem edge_table : ∀ r∈modes,∀ c∈keys,c≠3 → ∀ k : Fin (1001/c+1),
    let t := c*(k:ℕ)-1
    (t=3 ∨ t=r ∨ t%3=1) → t.Prime → (1+1/(c:ℚ))*supplier r t≤ supplier r c := by decide +kernel

theorem key_positive : ∀ c∈keys,0<c := by decide +kernel

theorem small_edge (r : ℕ) (rm : r∈modes) (c : ℕ) (ck : c∈keys) (cn : c≠3)
    (t : Fin 1001) (tp : (t:ℕ).Prime) (cls : (t:ℕ)=3 ∨ (t:ℕ)=r ∨ (t:ℕ)%3=1)
    (dvd : c∣(t:ℕ)+1) : (1+1/(c:ℚ))*supplier r (t:ℕ)≤ supplier r c := by
  obtain ⟨k,eq⟩ := dvd
  have lk : k≤1001/c := (Nat.le_div_iff_mul_le (key_positive c ck)).mpr (by
    rw [Nat.mul_comm,←eq]
    have := t.isLt
    omega)
  have form : c*k-1=(t:ℕ) := by omega
  have claim := edge_table r rm c ck cn ⟨k,by omega⟩
  simpa only [form] using claim (by simpa only [form] using cls) (by simpa only [form] using tp)

theorem large_edge : ∀ r∈modes,∀ c∈keys,c≠3 → (1+1/(c:ℚ))*env 1001≤ supplier r c := by decide +kernel

theorem roots : ∀ r∈modes,1≤ supplier r 3 ∧ 1≤ supplier r 7 ∧ 1≤ supplier r 31 ∧ 1≤ supplier r 127 := by decide +kernel

theorem cost : ∀ r∈modes,1025/1024*(supplier r 3*supplier r 7*supplier r 31*supplier r 127)*(2048/2047)*(2101/2097)<2 := by decide +kernel
end SingleCorePrice
namespace SingleCoreFermat
open SingleCoreProduct
open SingleCorePrice (keys modes supplier env)
variable {a c z : ℕ} {S : Finset ℕ} (h : Data a c z S)
include h

theorem five_simple : 5∈S := by
  by_contra nofive
  obtain ⟨r,rs,three⟩ : ∃r∈S,3∣r+1 := by
    by_contra! none
    exact case_top3 h.simple (Ncond h) (Kcond h) (ratio h) h.balance h.exponent none
  have rm := allowed_inert h rs (by omega : r%3=2)
  have mode : r∈modes := by
    rcases List.mem_cons.mp rm with eq|rest
    · exact (nofive (eq ▸ rs)).elim
    · exact rest
  have zl := h.threshold
  have uniq := (facts h.simple (Kcond h) h.balance).2.2.1
  have owner {t : ℕ} (ts : t∈S) (dv : 3∣t+1) : t=r :=
    uniq 3 Nat.prime_three (by decide) (by simp; omega) t ts r rs dv three
  have bds (t : ℕ) (ts : t∈S) : 1+1/(t:ℚ)≤ supplier r t ∧ supplier r t≤env t := by
    by_cases mem : t∈keys
    · exact SingleCorePrice.bounds r mode t mem
    · rw [SingleCorePrice.outside mode mem]
      exact ⟨one_add_le_B (h.simple t ts).1.two_le,le_rfl⟩
  apply master h.simple (Ncond h) (Kcond h) (ratio h) h.balance h.exponent (supplier r) bds
  · intro t ts q qs div _ diff
    have qk : q∈keys := by by_contra out; exact diff (SingleCorePrice.outside mode out)
    by_cases eq : q=3
    · subst q
      rw [owner ts div]
      exact SingleCorePrice.core_edge r mode
    by_cases low : t≤1000
    · have cls : t=3 ∨ t=r ∨ t%3=1 := by
        by_cases m0 : t%3=0
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (h.simple t ts).1).mp (by omega)).symm
        by_cases m1 : t%3=1
        · exact Or.inr (Or.inr m1)
        · exact Or.inr (Or.inl (owner ts (by omega)))
      exact SingleCorePrice.small_edge r mode q qk eq ⟨t,by omega⟩ (h.simple t ts).1 cls div
    · have rate : env t≤env 1001 := B_anti (by decide : 2≤1001) (by omega : 1001≤t)
      have qpos : 0<(q:ℚ) := by exact_mod_cast (h.simple q qs).1.pos
      exact (mul_le_mul_of_nonneg_left ((bds t ts).2.trans rate) (by positivity)).trans
        (SingleCorePrice.large_edge r mode q qk eq)
  · exact SingleCorePrice.roots r mode
  · exact SingleCorePrice.cost r mode

theorem inert_simple_is_five {p : ℕ} (mem : p∈S) (cls : p%3=2) : p=5 := by
  have zl := h.threshold
  exact (facts h.simple (Kcond h) h.balance).2.2.1 3 Nat.prime_three (by decide) (by simp; omega)
    p mem 5 (five_simple h) (by omega) (by decide)

end SingleCoreFermat
namespace Erdos1052.CoreBounds

abbrev sigmaU (b : ℕ) := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)

-- A multiplicative weight bounds the entire contribution of primes above x.
-- For an odd prime q in the completion, d q is the odd part of q+1.
def weight (x p : ℕ) : ℚ :=
  if p ≤ x then 1 + 2 / (x : ℚ) else (p : ℚ) / (p - 1 : ℚ)

def weightProd (x n : ℕ) : ℚ := (n.primeFactorsList.map (weight x)).prod

theorem weight_bounds {x : ℕ} (hx : 1 ≤ x) (p : ℕ) :
    1 ≤ weight x p ∧ weight x p ≤ 1 + 2 / (x : ℚ) := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  by_cases hp : p ≤ x
  · rw [weight, if_pos hp]
    constructor <;> linarith [show 0 ≤ 2 / (x : ℚ) by positivity]
  · rw [weight, if_neg hp]
    have hpx : (x : ℚ) + 1 ≤ p := by exact_mod_cast (show x + 1 ≤ p by omega)
    have hden : (0 : ℚ) < p - 1 := by linarith
    constructor
    · apply (le_div_iff₀ hden).2
      linarith
    · rw [div_le_iff₀ hden]
      field_simp
      nlinarith

theorem weightProd_bounds {x : ℕ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ weightProd x n ∧ weightProd x n ≤ (1 + 2 / (x : ℚ)) ^ n.primeFactorsList.length := by
  unfold weightProd
  induction n.primeFactorsList with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    obtain ⟨h1, h2⟩ := weight_bounds hx p
    constructor
    · simpa using mul_le_mul h1 ih.1 (by norm_num : (0 : ℚ) ≤ 1) (by linarith)
    · rw [mul_comm (weight x p)]
      exact mul_le_mul ih.2 h2 (by linarith) (by positivity)

theorem weightProd_prime (x : ℕ) {p : ℕ} (hp : p.Prime) : weightProd x p = weight x p := by
  simp [weightProd, Nat.primeFactorsList_prime hp]

theorem weightProd_mul (x : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weightProd x (a*b) = weightProd x a * weightProd x b := by
  simpa [weightProd] using ((Nat.perm_primeFactorsList_mul ha hb).map (weight x)).prod_eq

theorem weightProd_dvd {x a b : ℕ} (hx : 1 ≤ x) (hb : b ≠ 0) (hd : a ∣ b) :
    weightProd x a ≤ weightProd x b := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨ha, hk⟩ := mul_ne_zero_iff.mp hb
  rw [weightProd_mul x ha hk]
  have h1 := (weightProd_bounds hx a).1
  have h2 := (weightProd_bounds hx k).1
  simpa using mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ weightProd x a)

theorem weightProd_finset (x : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ q ∈ S, f q ≠ 0) :
    weightProd x (∏ q ∈ S, f q) = ∏ q ∈ S, weightProd x (f q) := by
  induction S using Finset.induction_on with
  | empty => simp [weightProd]
  | @insert p S hp ih =>
    have hS (q : ℕ) (hq : q ∈ S) := hf q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      weightProd_mul x (hf _ (Finset.mem_insert_self p S)) (Finset.prod_ne_zero_iff.mpr hS),
      ih hS]

def pathBound (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

abbrev oddPart (n : ℕ) := ordCompl[2] n

theorem oddPart_prod (S : Finset ℕ) (f : ℕ → ℕ) :
    oddPart (∏ q ∈ S, f q) = ∏ q ∈ S, oddPart (f q) := by
  induction S using Finset.induction_on with
  | empty => simp [oddPart]
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq, ← ih]
    exact Nat.ordCompl_mul _ _ 2

theorem twice_oddPart_shift_le {q : ℕ} (hq : Odd q) : 2 * oddPart (1 + q) ≤ q + 1 := by
  have h2 : 2 ∣ 1 + q := by
    rw [Nat.add_comm, ← even_iff_two_dvd]
    exact hq.add_one
  obtain ⟨r, hr⟩ := h2
  have hpart : oddPart (1 + q) = oddPart r := by
    rw [hr, show 2 * r = 2 ^ 1 * r by simp]
    exact Nat.ordCompl_self_pow_mul _ _ Nat.prime_two
  have hle := Nat.le_of_dvd (by omega : 0 < r) (Nat.ordCompl_dvd r 2)
  rw [hpart]
  change r / _ ≤ r at hle
  dsimp [oddPart]
  omega

theorem local_weight {x q d : ℕ} (hx : 1 ≤ x) (hq : q.Prime) (hxq : x < q)
    (hd : 0 < d) (hsize : 2*d ≤ q+1) :
    (1 + 1 / (q : ℚ)) * weightProd x q ≤
      weightProd x d * (if d = 1 then pathBound q else 1) := by
  rw [weightProd_prime x hq, weight, if_neg (by omega : ¬ q ≤ x)]
  have hx' : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  have hqx : (x : ℚ) + 1 ≤ q := by exact_mod_cast (show x+1 ≤ q by omega)
  have hid : (1 + 1 / (q : ℚ)) * ((q : ℚ) / (q - 1 : ℚ)) = pathBound q := by
    unfold pathBound
    field_simp
  rw [hid]
  by_cases hroot : d = 1
  · subst d
    simp [weightProd]
  · rw [if_neg hroot, mul_one]
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime hroot
    have hpd : p ∣ d := Nat.minFac_dvd d
    have hpd' := Nat.le_of_dvd hd hpd
    have htwop : 2 * (p : ℚ) ≤ q + 1 := by exact_mod_cast (show 2*p ≤ q+1 by omega)
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have hw := weightProd_dvd hx hd.ne' hpd
    rw [weightProd_prime x hp] at hw
    apply le_trans _ hw
    unfold pathBound weight
    split_ifs with hpx
    · apply (div_le_iff₀ (by linarith)).2
      field_simp
      nlinarith
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith

theorem compatible_weight_bound {x D : ℕ} (S : Finset ℕ) (d : ℕ → ℕ) (hx : 1 ≤ x)
    (hD : D ≠ 0) (hS : ∀ q ∈ S, q.Prime ∧ x < q ∧ 0 < d q ∧ 2 * d q ≤ q + 1)
    (hdvd : (∏ q ∈ S, d q) ∣ D * ∏ q ∈ S, q) :
    (∏ q ∈ S, (1 + 1 / (q : ℚ))) ≤
      weightProd x D *
        ∏ q ∈ S, (if d q = 1 then pathBound q else 1) := by
  let U := ∏ q ∈ S, weightProd x q
  let M := ∏ q ∈ S, (if d q = 1 then pathBound q else 1)
  have hpos : 0 < U := Finset.prod_pos fun q _ => lt_of_lt_of_le zero_lt_one (weightProd_bounds hx q).1
  have hM : 0 ≤ M := by
    apply Finset.prod_nonneg
    intro q hq
    have hmin : (1 : ℚ) < q := by exact_mod_cast (hS q hq).1.one_lt
    split_ifs
    · unfold pathBound
      positivity
    · norm_num
  have hlocal := Finset.prod_le_prod (s := S)
    (f := fun q : ℕ => (1 + 1 / (q : ℚ)) * weightProd x q)
    (g := fun q : ℕ => weightProd x (d q) * (if d q = 1 then pathBound q else 1))
    (fun q _ => mul_nonneg (by positivity) (le_trans zero_le_one (weightProd_bounds hx q).1))
    (fun q hq => local_weight hx (hS q hq).1 (hS q hq).2.1 (hS q hq).2.2.1 (hS q hq).2.2.2)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hlocal
  have hq0 (q : ℕ) (hq : q ∈ S) := (hS q hq).1.ne_zero
  have hprod0 := Finset.prod_ne_zero_iff.mpr hq0
  have hg := weightProd_dvd hx (mul_ne_zero hD hprod0) hdvd
  rw [weightProd_mul x hD hprod0, weightProd_finset x S d (fun q hq => (hS q hq).2.2.1.ne'),
    weightProd_finset x S (fun q => q) hq0] at hg
  apply (le_of_mul_le_mul_right (a := U) _ hpos)
  calc (∏ q ∈ S, (1 + 1 / (q : ℚ))) * U ≤ (∏ q ∈ S, weightProd x (d q)) * M := hlocal
    _ ≤ (weightProd x D * U) * M := mul_le_mul_of_nonneg_right hg hM
    _ = (weightProd x D * M) * U := by ring

theorem compatible_tail_bound {x D : ℕ} (S : Finset ℕ) (d : ℕ → ℕ) (hx : 1 ≤ x)
    (hD : D ≠ 0) (hS : ∀ q ∈ S, q.Prime ∧ x < q ∧ 0 < d q ∧ 2 * d q ≤ q + 1)
    (hdvd : (∏ q ∈ S, d q) ∣ D * ∏ q ∈ S, q) :
    (∏ q ∈ S, (1 + 1 / (q : ℚ))) ≤
      (1 + 2 / (x : ℚ)) ^ D.primeFactorsList.length *
        ∏ q ∈ S, (if d q = 1 then pathBound q else 1) := by
  apply (compatible_weight_bound S d hx hD hS hdvd).trans
  apply mul_le_mul_of_nonneg_right (weightProd_bounds hx D).2
  apply Finset.prod_nonneg
  intro q hq
  have hmin : (1 : ℚ) < q := by exact_mod_cast (hS q hq).1.one_lt
  split_ifs
  · unfold pathBound; positivity
  · norm_num

end Erdos1052.CoreBounds

namespace Erdos1052.Core625

open Erdos1052.CoreBounds

abbrev demand (q : ℕ) := oddPart (1 + q)
abbrev demands (T : Finset ℕ) := ∏ q ∈ T, demand q
abbrev primesProduct (T : Finset ℕ) := ∏ q ∈ T, q
abbrev primeSupport (T : Finset ℕ) := ∀ q ∈ T, q.Prime ∧ q ≠ 2

def Splits (A B D : ℕ) (R : Finset ℕ) : Prop :=
  ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d * e = D ∧
    A * demands T = d * primesProduct T ∧ B * demands U = e * primesProduct U

theorem split_support (R : Finset ℕ) {A B D : ℕ} (hR : primeSupport R)
    (hbal : A * B * demands R = D * primesProduct R) : Splits A B D R := by
  induction R using Finset.strongInductionOn generalizing A B with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with hr | hr
    · subst R
      exact ⟨∅, ∅, A, B, by simp, by simp, by simpa using hbal, by simp, by simp⟩
    let p := R.max' hr
    have hp : p ∈ R := Finset.max'_mem R hr
    have hprime := (hR p hp).1
    have hnot : ¬ p ∣ demands R := by
      intro h
      apply OMA.R_Erdos1052_erdos_1052_R2.max_not_dvd_shift hr hR
      exact h.trans (Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.ordCompl_dvd (1+q) 2)
    have hdiv : p ∣ A * B := by
      have h : p ∣ D * primesProduct R := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) D
      rw [← hbal] at h
      exact (hprime.dvd_mul.mp h).resolve_right hnot
    have leftCase (a b : ℕ) (hb : a * b * demands R = D * primesProduct R) (hpa : p ∣ a) :
        Splits a b D R := by
      obtain ⟨w, rfl⟩ := hpa
      have hrem : w * demand p * b * demands (R.erase p) = D * primesProduct (R.erase p) := by
        apply Nat.eq_of_mul_eq_mul_left hprime.pos
        calc p * (w * demand p * b * demands (R.erase p))
            = (p*w) * b * (demand p * demands (R.erase p)) := by ac_rfl
          _ = (p*w) * b * demands R := by rw [Finset.mul_prod_erase R demand hp]
          _ = D * primesProduct R := hb
          _ = p * (D * primesProduct (R.erase p)) := by
            rw [show primesProduct R = p * primesProduct (R.erase p) from
              (Finset.mul_prod_erase R (fun q : ℕ => q) hp).symm]
            ac_rfl
      obtain ⟨T,U,d,e,hdis,heq,hde,ht,hu⟩ := ih (R.erase p) (Finset.erase_ssubset hp)
        (fun q hq => hR q (Finset.mem_of_mem_erase hq)) hrem
      have hout : p ∉ T ∪ U := by simp [heq]
      have hT : p ∉ T := fun h => hout (Finset.mem_union_left U h)
      have hU : p ∉ U := fun h => hout (Finset.mem_union_right T h)
      refine ⟨insert p T,U,d,e,Finset.disjoint_insert_left.mpr ⟨hU,hdis⟩, ?_,hde, ?_,hu⟩
      · rw [Finset.insert_union, heq, Finset.insert_erase hp]
      · change p*w * (∏ q ∈ insert p T, demand q) = d * ∏ q ∈ insert p T, q
        rw [Finset.prod_insert hT, Finset.prod_insert hT]
        change p*w * (demand p * demands T) = d * (p * primesProduct T)
        calc p*w * (demand p * demands T) = p * (w * demand p * demands T) := by ac_rfl
          _ = p * (d * primesProduct T) := by rw [ht]
          _ = d * (p * primesProduct T) := by ac_rfl
    rcases hprime.dvd_mul.mp hdiv with ha | hb
    · exact leftCase A B hbal ha
    · obtain ⟨T,U,d,e,hd,he,hde,ht,hu⟩ := leftCase B A (by simpa [mul_comm B A] using hbal) hb
      exact ⟨U,T,e,d,hd.symm, (Finset.union_comm U T).trans he, (Nat.mul_comm e d).trans hde, hu, ht⟩

abbrev gain (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)
abbrev abundancy (T : Finset ℕ) : ℚ := ∏ q ∈ T, gain q

theorem gain_one_le (q : ℕ) : 1 ≤ gain q :=
  le_add_of_nonneg_right (by positivity)

theorem gain_le_total {T : Finset ℕ} {q : ℕ} (hq : q ∈ T) : gain q ≤ abundancy T := by
  have h : 1 ≤ abundancy (T.erase q) := Finset.one_le_prod fun r _ => gain_one_le r
  calc gain q = gain q * 1 := (mul_one _).symm
    _ ≤ gain q * abundancy (T.erase q) := mul_le_mul_of_nonneg_left h (zero_le_one.trans (gain_one_le _))
    _ = abundancy T := Finset.mul_prod_erase T gain hq

theorem prime_mem_of_dvd {R : Finset ℕ} (hr : primeSupport R) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ primesProduct R) : p ∈ R := by
  obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
  simpa only [((hr q hq).1.dvd_iff_eq hp.ne_one).mp hdiv] using hq

end Erdos1052.Core625

namespace Erdos1052.Core625

open Erdos1052.CoreBounds

abbrev shifted (S : Finset ℕ) := ∏ q ∈ S, (1+q)
abbrev twoCount (S : Finset ℕ) := ∑ q ∈ S, (1+q).factorization 2

theorem abundancy_cross {S : Finset ℕ} (hp : primeSupport S) :
    abundancy S * (primesProduct S : ℚ) = (shifted S : ℚ) := by
  simp only [primesProduct, shifted, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have H : (q : ℚ) ≠ 0 := by exact_mod_cast (hp q hq).1.ne_zero
  unfold gain
  field_simp
  ring

theorem shifted_eq (S : Finset ℕ) : shifted S = 2^twoCount S * demands S := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun q _ => (Nat.ordProj_mul_ordCompl_eq_self (1+q) 2).symm)

theorem group_ratio {S : Finset ℕ} (hp : primeSupport S) {A j : ℕ}
    (hb : A * demands S = 5^j * primesProduct S) :
    (A : ℚ) * abundancy S = (2:ℚ)^twoCount S * 5^j := by
  have h : (A : ℚ) * (demands S : ℚ) = (5 : ℚ)^j * (primesProduct S : ℚ) := by exact_mod_cast hb
  have hz : primesProduct S ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).1.ne_zero)
  have hzn : (primesProduct S : ℚ) ≠ 0 := by exact_mod_cast hz
  apply mul_right_cancel₀ hzn
  rw [mul_assoc, abundancy_cross hp, shifted_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (A : ℚ) * (2 ^ twoCount S * (demands S : ℚ))
      = 2 ^ twoCount S * (A * (demands S : ℚ)) := by ring
    _ = _ := by rw [h]; ring

end Erdos1052.Core625

namespace Erdos1052.Core625

open Erdos1052.CoreBounds

def mersenneFactor (t : ℕ) : ℚ := (2:ℚ)^t / (2^t-2)
def mersenneBound (t : ℕ) : ℚ := (2:ℚ)^t / (2^t-4)

theorem large_mersenne_product (K : Finset ℕ) {s : ℕ} (hs : 13 ≤ s)
    (hK : ∀ t ∈ K, s ≤ t) : (∏ t ∈ K, mersenneFactor t) ≤ mersenneBound s := by
  induction K using Finset.strongInductionOn generalizing s with
  | _ K ih =>
    have hs0 : (4:ℚ) < 2^s := lt_of_lt_of_le (by norm_num : (4:ℚ) < 2^13)
      (pow_le_pow_right₀ (by norm_num) hs)
    rcases K.eq_empty_or_nonempty with hk | hk
    · subst K
      simp only [Finset.prod_empty, mersenneBound]
      apply (le_div_iff₀ (by linarith)).2
      linarith
    let t := K.min' hk
    have ht := Finset.min'_mem K hk
    have hst : s ≤ t := hK t ht
    have hpow : (2:ℚ)^s ≤ 2^t := pow_le_pow_right₀ (by norm_num) hst
    have hinc : ∀ j ∈ K.erase t, t+1 ≤ j := by
      intro j hj
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      have := Finset.min'_le K j hj
      change t ≤ j at this
      omega
    have hrec := ih (K.erase t) (Finset.erase_ssubset ht) (s := t+1) (by omega) hinc
    rw [← Finset.mul_prod_erase K mersenneFactor ht]
    calc mersenneFactor t * (∏ j ∈ K.erase t, mersenneFactor j)
        ≤ mersenneFactor t * mersenneBound (t+1) :=
          mul_le_mul_of_nonneg_left hrec (div_nonneg (by positivity) (by linarith))
      _ ≤ mersenneBound t := by
        unfold mersenneFactor mersenneBound
        have h2 : 0 < (2:ℚ)^t-2 := by linarith
        have h4 : 0 < (2:ℚ)^t*2-4 := by linarith
        rw [pow_succ, div_mul_div_comm, div_le_div_iff₀ (mul_pos h2 h4) (by linarith)]
        nlinarith
      _ ≤ mersenneBound s := by
        unfold mersenneBound
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

end Erdos1052.Core625

namespace Erdos1052.OddExponent

open Erdos1052.Core625 Erdos1052.CoreBounds

/-- A factor with no remaining core divisor has exactly the displayed 2-adic size. -/
theorem neutral_size {T : Finset ℕ} (hp : primeSupport T) {s w A : ℕ}
    (hs : 2 ≤ s) (hw : 2*s ≤ w)
    (hA : A*(2^s+1) = 2^s*2^w+1)
    (hd : A*demands T = primesProduct T) (hb : abundancy T < 2) :
    (A:ℚ)*abundancy T = 2^w ∧ (∀ q ∈ T, 2^s < q) := by
  let Y : ℚ := 2^s
  let L : ℚ := 2^w
  have hY : (4:ℚ) ≤ Y := calc
    (4:ℚ) = 2^2 := by norm_num
    _ ≤ Y := pow_le_pow_right₀ (by norm_num) hs
  have hL : Y^2 ≤ L := by
    dsimp [Y,L]
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha : (A:ℚ)*(Y+1) = Y*L+1 := by dsimp [Y,L]; exact_mod_cast hA
  have large : 1 < L := by nlinarith [sq_nonneg (Y-4)]
  have hlt : (A:ℚ) < L := by
    apply (lt_of_mul_lt_mul_right (a:=Y+1) _ (by linarith))
    nlinarith
  have hgt : L < 2*(A:ℚ) := by
    apply (lt_of_mul_lt_mul_right (a:=Y+1) _ (by linarith))
    nlinarith [mul_nonneg (show 0 ≤ Y-1 by linarith) (show 0 ≤ L by linarith)]
  have eq : (A:ℚ)*abundancy T = 2^twoCount T := by
    simpa using group_ratio hp (j:=0) (by simpa using hd)
  have hlow := mul_le_mul_of_nonneg_left
    (Finset.one_le_prod (s:=T) fun q _ => gain_one_le q) (show 0 ≤ (A:ℚ) by positivity)
  have hhigh := mul_lt_mul_of_pos_left hb (show 0 < (A:ℚ) by linarith)
  have he : twoCount T = w := by
    rcases lt_trichotomy (twoCount T) w with h|h|h
    · have hx : (2:ℚ)^(twoCount T+1) ≤ L := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hx
      linarith
    · exact h
    · have hx : (2:ℚ)^(w+1) ≤ 2^twoCount T := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hx
      change L*2 ≤ _ at hx
      linarith
  rw [he] at eq
  refine ⟨eq,?_⟩
  intro q hq
  by_contra! hn
  have hnq : (q:ℚ) ≤ Y := by dsimp [Y]; exact_mod_cast hn
  have qpos : 0 < (q:ℚ) := by exact_mod_cast (hp q hq).1.pos
  have hg := mul_le_mul_of_nonneg_left (gain_le_total hq) (show 0 ≤ (A:ℚ) by positivity)
  rw [eq] at hg
  change (A:ℚ)*(1+1/(q:ℚ)) ≤ L at hg
  have hg' := (mul_le_mul_iff_of_pos_right qpos).mpr hg
  field_simp at hg'
  nlinarith [mul_nonneg (sub_nonneg.mpr hnq) (sub_nonneg.mpr hlt.le)]

theorem neutral_root_tail {T : Finset ℕ} (hp : primeSupport T) {s : ℕ}
    (hs : 13 ≤ s) (heven : Even s) (hcomp : ¬(2^(s+1)-1 : ℕ).Prime)
    (hb : ∀ q ∈ T, 2^s < q) (hd : demands T ∣ primesProduct T) :
    abundancy T ≤ mersenneBound (s+3) := by
  let R := T.filter (fun q => demand q = 1)
  let t := fun q : ℕ => (1+q).factorization 2
  have hR (q : ℕ) (hq : q ∈ R) : q ∈ T ∧ demand q = 1 := Finset.mem_filter.mp hq
  have hpow (q : ℕ) (hq : q ∈ R) : 2 ^ t q = 1+q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    change 2 ^ t q * demand q = 1+q at h
    simpa only [(hR q hq).2,mul_one] using h
  have hinj : Set.InjOn t R := by
    intro q hq p hp he
    have h1 := hpow q hq
    have h2 := hpow p hp
    rw [show t q = t p from he] at h1
    omega
  have hmin (q : ℕ) (hq : q ∈ R) : s+3 ≤ t q := by
    have hv := hpow q hq
    have hval : 2^t q - 1 = q := by omega
    have hq' := (hp q (hR q hq).1).1
    have ht : s < t q := by
      by_contra! hn
      have := Nat.pow_le_pow_right (n:=2) (by decide) hn
      have := hb q (hR q hq).1
      omega
    have h1 : t q ≠ s+1 := by
      intro he
      rw [he] at hval
      exact hcomp (hval ▸ hq')
    have hprime : (t q).Prime := Nat.Prime.of_mersenne (by simpa [mersenne,hval] using hq')
    have hodd := hprime.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := hodd
    obtain ⟨k,hk⟩ := heven
    omega
  have hid (q : ℕ) (hq : q ∈ R) : pathBound q = mersenneFactor (t q) := by
    have hv : (2:ℚ) ^ t q = 1+q := by exact_mod_cast hpow q hq
    unfold pathBound mersenneFactor
    rw [hv]
    congr 1 <;> ring
  have hweight := compatible_tail_bound T demand (x:=1) (D:=1) (by decide) (by decide)
    (fun q hq => ⟨(hp q hq).1,(hp q hq).1.one_lt,Nat.ordCompl_pos 2 (by omega),
      twice_oddPart_shift_le ((hp q hq).1.odd_of_ne_two (hp q hq).2)⟩) (by simpa using hd)
  have hr : abundancy T ≤ ∏ q ∈ R, pathBound q := by
    simpa [R, Finset.prod_filter, abundancy, gain] using hweight
  apply hr.trans
  have heq : (∏ q ∈ R, pathBound q) = ∏ j ∈ R.image t, mersenneFactor j := by
    rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl hid
  rw [heq]
  apply large_mersenne_product (R.image t) (by omega)
  intro j hj
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
  exact hmin q hq

/-- Any such quotient requires at least one prime factor of the repeated core. -/
theorem nonneutral_block {T : Finset ℕ} (hp : primeSupport T) {A D s w : ℕ}
    (hs : 16 ≤ s) (heven : Even s) (hcomp : ¬(2^(s+1)-1 : ℕ).Prime)
    (hw : 2*s ≤ w) (hA : A*(2^s+1) = 2^s*2^w+1)
    (hd : A*demands T = D*primesProduct T) (hb : abundancy T < 2) : D ≠ 1 := by
  rintro rfl
  rw [one_mul] at hd
  obtain ⟨heq,hq⟩ := neutral_size hp (by omega) hw hA hd hb
  have ht := neutral_root_tail hp (by omega) heven hcomp hq
    (show demands T ∣ primesProduct T from hd ▸ dvd_mul_left _ _)
  let Y : ℚ := 2^s
  let L : ℚ := 2^w
  have hy : (4:ℚ) ≤ Y := calc
    (4:ℚ) = 2^2 := by norm_num
    _ ≤ Y := pow_le_pow_right₀ (by norm_num) (show 2 ≤ s by omega)
  have hl : Y^2 ≤ L := by
    dsimp [Y,L]; rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha : (A:ℚ)*(Y+1) = Y*L+1 := by dsimp [Y,L]; exact_mod_cast hA
  change (A:ℚ)*abundancy T = L at heq
  unfold mersenneBound at ht
  rw [pow_add] at ht
  change abundancy T ≤ Y*8/(Y*8-4) at ht
  have hprod := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (show 0<Y*8-4 by linarith)).mp ht) (show 0 ≤ (A:ℚ) by positivity)
  have hlin : L*(2*Y-1) ≤ (A:ℚ)*2*Y := by nlinarith only [hprod, heq, congrArg (fun x => x*Y) heq]
  have hh := mul_le_mul_of_nonneg_right hlin (show 0 ≤ Y+1 by linarith)
  nlinarith [congrArg (fun x => x*Y) ha, mul_nonneg (show 0≤Y-1 by linarith) (sub_nonneg.mpr hl),
    mul_nonneg (show 0 ≤ Y-3 by linarith) (sq_nonneg Y), sq_nonneg (Y-2)]

def requiresCore (A : ℕ) : Prop := ∀ (T : Finset ℕ), primeSupport T →
  ∀ D : ℕ, A*demands T = D*primesProduct T → abundancy T < 2 → D ≠ 1

theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    sigmaU (2^a*c) = (2^a+1)*sigmaU c := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  unfold sigmaU
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem normalize {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0)
    {S : Finset ℕ} (hp : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hd : sigmaU (2^a*c)*shifted S = 2*(2^a*c)*primesProduct S) :
    primeSupport S ∧ (∀ q ∈ S, ¬ q ∣ c) ∧ abundancy S < 2 ∧
    oddPart (sigmaU c)*(2^a+1)*demands S = c*primesProduct S := by
  have h2d : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  have hs : primeSupport S := fun q hq =>
    ⟨(hp q hq).1, fun he => (hp q hq).2 (he ▸ h2d)⟩
  have hcop (q : ℕ) (hq : q ∈ S) (hu : q ∣ c) : False := (hp q hq).2 (dvd_mul_of_dvd_right hu _)
  rw [sigma_power_two_times ha hc hc0] at hd
  refine ⟨hs,hcop,?_,?_⟩
  · have hsig : c ≤ sigmaU c := calc
      c = _ := (OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hc0).symm
      _ ≤ _ := Finset.prod_le_prod' (fun q _ => Nat.le_add_left _ _)
    have hcQ : (0:ℚ) < c := by exact_mod_cast (Nat.pos_of_ne_zero hc0)
    have hsQ : (c:ℚ) ≤ sigmaU c := by exact_mod_cast hsig
    have hprod : 0 < (primesProduct S:ℚ) := by exact_mod_cast (Finset.prod_pos fun q hq => (hs q hq).1.pos)
    have hh : ((2:ℚ)^a+1)*(sigmaU c:ℚ)*(shifted S:ℚ) =
        2*(2^a*(c:ℚ))*(primesProduct S:ℚ) := by exact_mod_cast hd
    rw [← abundancy_cross hs,← mul_assoc] at hh
    have ht := mul_right_cancel₀ hprod.ne' hh
    by_contra! hn
    have h1 := mul_le_mul_of_nonneg_left hn (show (0:ℚ) ≤ (2^a+1)*(sigmaU c:ℚ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsQ (show (0:ℚ) ≤ 2^a by positivity)
    linarith
  · have mult (u v : ℕ) : oddPart (u*v) = oddPart u * oddPart v := Nat.ordCompl_mul _ _ _
    have strip (j u : ℕ) : oddPart (2^j*u)=oddPart u := Nat.ordCompl_self_pow_mul _ _ Nat.prime_two
    have hr : 2*(2^a*c)*primesProduct S = 2^(a+1)*(c*primesProduct S) := by rw [pow_succ]; ac_rfl
    have H := congrArg oddPart (hd.trans hr)
    have hM : ¬2 ∣ 2^a+1 := by have := dvd_pow_self 2 ha.ne'; omega
    have hm : oddPart (2^a+1)=2^a+1 := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (.inr hM)
    have hodd : oddPart c=c := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
      (.inr (by obtain ⟨i,hi⟩ := hc; omega))
    have hpr : oddPart (primesProduct S) = primesProduct S := by
      apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
      right
      intro h
      obtain ⟨q,hq,hq2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp h
      exact (hs q hq).2 (((hs q hq).1.dvd_iff_eq (by decide : 2 ≠ 1)).mp hq2)
    rw [mult,mult (2^a+1),strip,mult c,hm,hodd,hpr] at H
    have hop : oddPart (shifted S)=demands S := oddPart_prod S _
    simpa only [hop,mul_comm (2^a+1) (oddPart (sigmaU c))] using H

end Erdos1052.OddExponent

/-
# Distinct prime multipliers charge the core separately

The prime-index quotients at the same base are different cyclotomic
layers. They can be split off simultaneously, together with every cubic
layer. This counts the copies of three plus the distinct other primes.
-/

namespace Erdos1052.DistinctFactors

open Polynomial Erdos1052.CoreBounds Erdos1052.Core625 Erdos1052.OddExponent

noncomputable def layer (h i : ℕ) : ℕ := (eval (-(2:ℤ)^h) (cyclotomic i ℤ)).natAbs

theorem all_layers (h : ℕ) {b : ℕ} (hb : Odd b) :
    (∏ i ∈ b.divisors, layer h i)=2^(h*b)+1 := by
  have hv := congrArg (eval (-(2:ℤ)^h)) (prod_cyclotomic_eq_X_pow_sub_one hb.pos ℤ)
  rw [eval_prod,eval_sub,eval_pow,eval_X,eval_one,hb.neg_pow,← pow_mul] at hv
  have hh := congrArg Int.natAbsHom hv
  rw [map_prod] at hh
  change (∏ i ∈ b.divisors, layer h i)= (-(2:ℤ)^(h*b)-1).natAbs at hh
  rw [show -(2:ℤ)^(h*b)-1= -((2:ℤ)^(h*b)+1) by ring,Int.natAbs_neg] at hh
  have hvn : (2:ℤ)^(h*b)+1 = ((2^(h*b)+1:ℕ):ℤ) := by push_cast; rfl
  simpa only [hvn,Int.natAbs_natCast] using hh

theorem prime_power_layer (h : ℕ) {p : ℕ} (hp : p.Prime) (ho : Odd p) (j : ℕ) :
    layer h (p^(j+1))*(2^(h*p^j)+1)=2^(h*p^(j+1))+1 := by
  have hj := all_layers h (show Odd (p^j) from ho.pow)
  have hn := all_layers h (show Odd (p^(j+1)) from ho.pow)
  rw [Nat.prod_divisors_prime_pow hp] at hj hn
  rwa [Finset.prod_range_succ,hj,mul_comm] at hn

/-- All prime-index factors in P divide the remaining quotient simultaneously;
no pairwise-coprimality assumption on their evaluated integer values is needed. -/
theorem independent_layers (h : ℕ) {b j : ℕ} (hb : Odd b) (hj : Odd j) (hjb : j∣b)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p∣b ∧ ¬ p∣j) :
    (∏ p ∈ P, layer h p)*(2^(h*j)+1) ∣ 2^(h*b)+1 := by
  have hdis : Disjoint P j.divisors := Finset.disjoint_left.mpr fun p hp h =>
    (hP p hp).2 (Nat.mem_divisors.mp h).1
  have hsub : P ∪ j.divisors ⊆ b.divisors := by
    intro p hp
    rcases Finset.mem_union.mp hp with hm | hm
    · exact Nat.mem_divisors.mpr ⟨(hP p hm).1,hb.pos.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hm).1.trans hjb,hb.pos.ne'⟩
  have hdiv := Finset.prod_dvd_prod_of_subset _ _ (layer h) hsub
  rwa [Finset.prod_union hdis,all_layers h hj,all_layers h hb] at hdiv

theorem prime_power_charges {h p j : ℕ} (hh : 16≤h) (he : Even h)
    (hp : p.Prime) (ho : Odd p) (hc : ¬(h*p^j+1).Prime) :
    requiresCore (layer h (p^(j+1))) := by
  have hs : 16≤h*p^j := hh.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
  have hw : 2*(h*p^j)≤(h*p^j)*(p-1) := by
    rw [Nat.mul_comm 2 _]
    apply Nat.mul_le_mul_left
    have := hp.two_le
    obtain ⟨k,hk⟩ := ho
    omega
  intro T hT D hD hsmall
  apply nonneutral_block hT hs (he.mul_right _) (fun hpr => hc (Nat.Prime.of_mersenne hpr))
    hw _ hD hsmall
  rw [← pow_add,show h*p^j+(h*p^j)*(p-1)=h*p^(j+1) by
    rw [pow_succ,← Nat.mul_assoc,Nat.add_comm,← Nat.mul_succ]; congr 1; have := hp.pos; omega]
  exact prime_power_layer h hp ho j

end Erdos1052.DistinctFactors

/- A neutral cyclotomic layer cannot start at an even exponent equal to 1 modulo 5. -/

namespace Erdos1052.OddResidue

open Erdos1052.Core625 Erdos1052.CoreBounds Erdos1052.OddExponent Erdos1052.DistinctFactors

def oddTail (s : ℕ) : ℚ := (3*2^s)/(3*2^s-8)

theorem odd_roots_product (K : Finset ℕ) {s : ℕ} (hs : 3 ≤ s)
    (hK : ∀ t∈K, s≤t ∧ Odd t) : (∏ t∈K, mersenneFactor t) ≤ oddTail s := by
  induction K using Finset.strongInductionOn generalizing s with
  | _ K ih =>
    have hs0 : (4:ℚ)<2^s := lt_of_lt_of_le (by norm_num : (4:ℚ)<2^3)
      (pow_le_pow_right₀ (by norm_num) hs)
    rcases K.eq_empty_or_nonempty with hk|hk
    · subst K; simp only [Finset.prod_empty,oddTail]
      apply (le_div_iff₀ (by linarith)).mpr; linarith
    let t := K.min' hk
    have ht := Finset.min'_mem K hk
    obtain ⟨hst,hto⟩ := hK t ht
    have hpow : (2:ℚ)^s≤2^t := pow_le_pow_right₀ (by norm_num) hst
    have hinc (j : ℕ) (hj : j∈K.erase t) : t+2≤j ∧ Odd j := by
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      have hle : t≤j := Finset.min'_le K j hj
      have hjo := (hK j hj).2
      refine ⟨?_,hjo⟩
      obtain ⟨x,hx⟩ := hto; obtain ⟨y,hy⟩ := hjo; omega
    have hrec := ih (K.erase t) (Finset.erase_ssubset ht) (s:=t+2) (by omega) hinc
    rw [← Finset.mul_prod_erase K mersenneFactor ht]
    calc mersenneFactor t * (∏ j∈K.erase t, mersenneFactor j)
         ≤ mersenneFactor t * oddTail (t+2) :=
           mul_le_mul_of_nonneg_left hrec (div_nonneg (by positivity) (by linarith))
      _ ≤ oddTail t := by
        unfold mersenneFactor oddTail
        rw [pow_add,show (2:ℚ)^2=4 by norm_num,div_mul_div_comm,
          div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith
      _ ≤ oddTail s := by
        unfold oddTail
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

private theorem tail_after_root {V : Finset ℕ} {s : ℕ} (hs : 16 ≤ s) (he : Even s)
    (hp : primeSupport V) (hlarge : ∀ q∈V, 2^s<q) (habs : 2^(s+1)-1∉V) :
    (∏ q∈V, if demand q=1 then pathBound q else 1) ≤ oddTail (s+3) := by
  let R := V.filter fun q => demand q=1
  let t := fun q : ℕ => (1+q).factorization 2
  have hR (q : ℕ) (hq : q∈R) : q∈V ∧ demand q=1 := Finset.mem_filter.mp hq
  have hpow (q : ℕ) (hq : q∈R) : 2^t q=1+q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    change 2^t q*demand q=1+q at h
    simpa only [(hR q hq).2,mul_one] using h
  have hmin (q : ℕ) (hq : q∈R) : s+3≤t q ∧ Odd (t q) := by
    have hv := hpow q hq
    have hval : 2^t q-1=q := by omega
    have ht : s<t q := by
      by_contra! hn
      have := Nat.pow_le_pow_right (n:=2) (by decide) hn
      have := hlarge q (hR q hq).1
      omega
    have h1 : t q≠s+1 := fun hh => habs (by rw [← hh,hval]; exact (hR q hq).1)
    have hprime : (t q).Prime := Nat.Prime.of_mersenne (by simpa [mersenne,hval] using (hp q (hR q hq).1).1)
    have ho := hprime.odd_of_ne_two (by omega)
    refine ⟨?_,ho⟩
    obtain ⟨j,hj⟩ := ho; obtain ⟨k,hk⟩ := he; omega
  have hinj : Set.InjOn t R := by
    intro q hq p hp heq
    have h1 := hpow q hq; have h2 := hpow p hp
    rw [show t q=t p from heq] at h1; omega
  have hid (q : ℕ) (hq : q∈R) : pathBound q=mersenneFactor (t q) := by
    have hv : (2:ℚ)^t q=1+q := by exact_mod_cast hpow q hq
    unfold pathBound mersenneFactor; rw [hv]; congr 1 <;> ring
  change (∏ q∈V, if demand q=1 then pathBound q else 1)≤_
  rw [← Finset.prod_filter]
  change (∏ q∈R, pathBound q)≤_
  have heq : (∏ q∈R, pathBound q)=∏ j∈R.image t, mersenneFactor j := by
    rw [Finset.prod_image hinj]; exact Finset.prod_congr rfl hid
  rw [heq]; apply odd_roots_product _ (by omega)
  intro j hj; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
  exact hmin q hq

private theorem no_doubled_prime {T : Finset ℕ} (hT : primeSupport T) {r : ℕ} (hr : r.Prime) :
    ¬r*r∣primesProduct T := by
  intro hd
  have hm := prime_mem_of_dvd hT hr ((dvd_mul_right r r).trans hd)
  rw [show primesProduct T=r*primesProduct (T.erase r) from
    (Finset.mul_prod_erase T id hm).symm] at hd
  have h := prime_mem_of_dvd (R:=T.erase r) (fun q hq => hT q (Finset.mem_of_mem_erase hq))
    hr ((Nat.mul_dvd_mul_iff_left hr.pos).mp hd)
  exact (Finset.mem_erase.mp h).1 rfl

private theorem one_supplier {T : Finset ℕ} (hT : primeSupport T) {r x y : ℕ} (hr : r.Prime)
    (hd : demands T∣primesProduct T) (hx : x∈T) (hy : y∈T)
    (hxr : r∣demand x) (hyr : r∣demand y) : x=y := by
  by_contra hne
  have hsub : ({x,y} : Finset ℕ)⊆T := by
    intro q hq
    rcases Finset.mem_insert.mp hq with hq|hq
    · exact hq ▸ hx
    · exact (Finset.mem_singleton.mp hq) ▸ hy
  have hdiv := Finset.prod_dvd_prod_of_subset _ _ demand hsub
  rw [Finset.prod_insert (by simpa using hne),Finset.prod_singleton] at hdiv
  exact no_doubled_prime hT hr (((Nat.mul_dvd_mul hxr hyr).trans hdiv).trans hd)

private theorem path_bound_anti {x y : ℕ} (hx : 1<x) (hxy : x≤y) : pathBound y≤pathBound x := by
  have hx' : (1:ℚ)<x := by exact_mod_cast hx
  have hxy' : (x:ℚ)≤y := by exact_mod_cast hxy
  unfold pathBound
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private theorem one_le_path {x : ℕ} (hx : 1<x) : 1≤pathBound x := by
  have hx' : (1:ℚ)<x := by exact_mod_cast hx
  apply (le_div_iff₀ (by linarith : 0<(x:ℚ)-1)).mpr; linarith

/-- Removing r can introduce at most one additional root. Its size is at least H. -/
private theorem trim_root {T : Finset ℕ} (hp : primeSupport T) {r H : ℕ} (hr : r.Prime)
    (hH : 1<H) (hd : demands T∣primesProduct T)
    (hnext : ∀ q∈T, r∣demand q → H≤q) :
    abundancy (T.erase r) ≤ pathBound H *
      ∏ q∈T.erase r, if demand q=1 then pathBound q else 1 := by
  let V := T.erase r
  let f := fun q => ordCompl[r] (demand q)
  have hv (q : ℕ) (hq : q∈V) : q∈T := Finset.mem_of_mem_erase hq
  have hpos (q : ℕ) : 0<demand q := Nat.ordCompl_pos 2 (by omega)
  have hfd (q : ℕ) : f q∣demand q := Nat.ordCompl_dvd _ _
  have hd0 : (∏ q∈V, f q)∣primesProduct T :=
    ((Finset.prod_dvd_prod_of_dvd f demand (fun q _ => hfd q)).trans
      (Finset.prod_dvd_prod_of_subset _ _ demand (Finset.erase_subset r T))).trans hd
  have hfdV : (∏ q∈V, f q)∣primesProduct V := by
    by_cases hm : r∈T
    · rw [show primesProduct T=r*primesProduct V from (Finset.mul_prod_erase T id hm).symm] at hd0
      have hcop : r.Coprime (∏ q∈V, f q) := Nat.coprime_prod_right_iff.mpr
        fun q _ => Nat.coprime_ordCompl hr (hpos q).ne'
      exact hcop.symm.dvd_of_dvd_mul_left hd0
    · simpa [V,Finset.erase_eq_of_notMem hm] using hd0
  have hlocal := compatible_tail_bound V f (x:=1) (D:=1) (by decide) (by decide)
    (fun q hq => ⟨(hp q (hv q hq)).1,(hp q (hv q hq)).1.one_lt,
      Nat.ordCompl_pos r (hpos q).ne',
      (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (hpos q) (hfd q))).trans
        (twice_oddPart_shift_le ((hp q (hv q hq)).1.odd_of_ne_two (hp q (hv q hq)).2))⟩)
    (by simpa using hfdV)
  have hl : abundancy V≤∏ q∈V, if f q=1 then pathBound q else 1 := by simpa [abundancy,gain] using hlocal
  let W := V.filter (fun q => r∣demand q)
  have hmem (q : ℕ) (hq : q∈W) : q∈V ∧ r∣demand q := Finset.mem_filter.mp hq
  have hW : (∏ q∈W, pathBound q)≤pathBound H := by
    rcases W.eq_empty_or_nonempty with h|h
    · rw [h,Finset.prod_empty]; exact one_le_path hH
    · obtain ⟨t,ht⟩ := h
      have ht' := hmem t ht
      have heq : W={t} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ht,fun q hq =>
        one_supplier hp hr hd (hv q (hmem q hq).1) (hv t ht'.1) (hmem q hq).2 ht'.2⟩
      rw [heq,Finset.prod_singleton]
      exact path_bound_anti hH (hnext t (hv t ht'.1) ht'.2)
  have hroot (q : ℕ) (hq : q∈V) : 0 ≤ (if demand q=1 then pathBound q else 1) := by
    split <;> first | exact zero_le_one | exact zero_le_one.trans (one_le_path (hp q (hv q hq)).1.one_lt)
  have hcomb : (∏ q∈V, if f q=1 then pathBound q else 1) ≤
      (∏ q∈V, if r∣demand q then pathBound q else 1)*∏ q∈V, if demand q=1 then pathBound q else 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro q hq; split <;> first | exact zero_le_one | exact zero_le_one.trans (one_le_path (hp q (hv q hq)).1.one_lt)
    · intro q hq
      by_cases hq' : r∣demand q
      · have hn : demand q≠1 := fun heq => hr.ne_one (Nat.dvd_one.mp (heq ▸ hq'))
        simp only [if_pos hq',if_neg hn,mul_one]
        split <;> first | exact le_rfl | exact one_le_path (hp q (hv q hq)).1.one_lt
      · have hf : f q=demand q := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hr).mpr (.inr hq')
        simp only [if_neg hq',one_mul,hf,le_refl]
  have hfirst : (∏ q∈V, if r∣demand q then pathBound q else 1)≤pathBound H := by
    simpa only [W,Finset.prod_filter] using hW
  exact (hl.trans hcomb).trans (mul_le_mul_of_nonneg_right hfirst (Finset.prod_nonneg hroot))

private theorem no_small_supplier {T : Finset ℕ} (hp : primeSupport T) {s : ℕ}
    (hs : 16 ≤ s) (he : Even s) (hm : s%10=6) (hlarge : ∀ q∈T, 2^s<q)
    (hd : demands T∣primesProduct T) {q : ℕ} (hq : q∈T)
    (hrd : 2^(s+1)-1∣demand q) : 8*(2^(s+1)-1)-1≤q := by
  let Y := 2^s
  let r := 2^(s+1)-1
  have hY : 65536≤Y := Nat.pow_le_pow_right (n:=2) (by decide) hs
  have hr : r+1=2*Y := by dsimp [r,Y]; rw [pow_succ]; omega
  have hqpr := (hp q hq).1
  have hqodd := hqpr.odd_of_ne_two (hp q hq).2
  have hqr : r∣1+q := hrd.trans (Nat.ordCompl_dvd _ 2)
  obtain ⟨k,hk⟩ := hqr
  have hmod11 : (2^(s+2))%11=3 := by
    have hs' : s+2=10*(s/10)+8 := by omega
    rw [hs',pow_add,pow_mul]
    have hv : Nat.ModEq 11 ((2^10)^(s/10)*2^8) (1^(s/10)*2^8) :=
      ((by decide : Nat.ModEq 11 (2^10) 1).pow _).mul_right _
    simpa [Nat.ModEq] using hv
  have hmod3 : Y%3=1 := by
    obtain ⟨u,hu⟩ := he
    have hs' : s=2*u := by omega
    dsimp [Y]; rw [hs',pow_mul]
    simpa [Nat.ModEq] using (by decide : Nat.ModEq 3 (2^2) 1).pow u
  have hh : 2^(s+2)=4*Y := by dsimp [Y]; rw [pow_add]; ring
  have hqY := hlarge q hq
  change Y<q at hqY
  change 8*r-1≤q
  by_contra! hn
  have hklt : k<8 := by
    by_contra! hge
    have := Nat.mul_le_mul_left r hge
    omega
  obtain ⟨z,hz⟩ := hqodd
  interval_cases k <;> norm_num at hk <;> try omega
  all_goals first
    | exact ((Nat.dvd_prime hqpr).mp (show 11∣q by omega)).elim (by decide) (by omega)
    | exact ((Nat.dvd_prime hqpr).mp (show 3∣q by omega)).elim (by decide) (by omega)
    | have h3 : 3∣demand q := Nat.dvd_ordCompl_of_dvd_not_dvd (show 3∣1+q by omega) (by decide)
      have hmem := prime_mem_of_dvd hp Nat.prime_three
        ((h3.trans (Finset.dvd_prod_of_mem demand hq)).trans hd)
      have := hlarge 3 hmem
      change Y<3 at this
      omega

theorem slow_root_tail {T : Finset ℕ} (hp : primeSupport T) {s : ℕ} (hs : 16 ≤ s)
    (he : Even s) (hm : s%10=6) (hlarge : ∀ q∈T, 2^s<q) (hd : demands T∣primesProduct T) :
    abundancy T < 1+63/(64*(2:ℚ)^s) := by
  let r := 2^(s+1)-1
  let H := 8*r-1
  have hYn : 65536≤2^s := Nat.pow_le_pow_right (n:=2) (by decide) hs
  have hrn : r+1=2*2^s := by dsimp [r]; rw [pow_succ]; omega
  have hHn : H+1=8*r := by dsimp [H]; omega
  have hH : 1<H := by omega
  have ht : 0≤oddTail (s+3) := by
    have hv : (4:ℚ)<2^(s+3) := lt_of_lt_of_le (by norm_num : (4:ℚ)<2^13)
      (pow_le_pow_right₀ (by norm_num) (by omega))
    exact div_nonneg (by positivity) (by linarith)
  have hupper : abundancy T≤gain r*pathBound H*oddTail (s+3) := by
    by_cases hrT : r∈T
    · have hsupply := trim_root hp (hp r hrT).1 hH hd (fun q hq hrd => no_small_supplier hp hs he hm hlarge hd hq hrd)
      have hafter := tail_after_root (V:=T.erase r) hs he (fun q hq => hp q (Finset.mem_of_mem_erase hq))
        (fun q hq => hlarge q (Finset.mem_of_mem_erase hq)) (Finset.notMem_erase _ _)
      rw [show abundancy T=gain r*abundancy (T.erase r) from (Finset.mul_prod_erase T gain hrT).symm,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsupply.trans
        (mul_le_mul_of_nonneg_left hafter (zero_le_one.trans (one_le_path hH)))) (zero_le_one.trans (gain_one_le r))
    · have hlocal := compatible_tail_bound T demand (x:=1) (D:=1) (by decide) (by decide)
        (fun q hq => ⟨(hp q hq).1,(hp q hq).1.one_lt,Nat.ordCompl_pos 2 (by omega),
          twice_oddPart_shift_le ((hp q hq).1.odd_of_ne_two (hp q hq).2)⟩) (by simpa using hd)
      have hlocal' : abundancy T ≤ ∏ q∈T, if demand q=1 then pathBound q else 1 := by simpa [abundancy,gain] using hlocal
      exact (hlocal'.trans (tail_after_root hs he hp hlarge hrT)).trans
        (le_mul_of_one_le_left ht (one_le_mul_of_one_le_of_one_le (gain_one_le r) (one_le_path hH)))
  let X : ℚ := 2^s
  have hX : (65536:ℚ)≤X := by dsimp [X]; exact_mod_cast hYn
  have hrq : (r:ℚ)+1=2*X := by dsimp [X]; exact_mod_cast hrn
  have hHq : (H:ℚ)+1=8*r := by exact_mod_cast hHn
  have hri : (r:ℚ)=2*X-1 := by linarith
  have hHi : (H:ℚ)=16*X-9 := by linarith
  apply lt_of_le_of_lt hupper
  unfold gain pathBound oddTail
  rw [hri,hHi,pow_add,show (2:ℚ)^3=8 by norm_num]
  change (1+1/(2*X-1))*((16*X-9+1)/(16*X-9-1))*((3*(X*8))/(3*(X*8)-8)) < 1+63/(64*X)
  have hc1 : (1+1/(2*X-1))*((16*X-9+1)/(16*X-9-1))=8*X/(8*X-5) := by
    have hfirst : 1+1/(2*X-1)=2*X/(2*X-1) := by
      apply (eq_div_iff (by linarith : 2*X-1≠0)).mpr
      rw [add_mul,div_mul_cancel₀ _ (by linarith)]; ring
    rw [hfirst,div_mul_div_comm,div_eq_div_iff
      (mul_ne_zero (by linarith) (by linarith)) (by linarith)]
    ring
  have hc2 : (3*(X*8))/(3*(X*8)-8)=3*X/(3*X-1) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have hc3 : 1+63/(64*X)=(64*X+63)/(64*X) := by
    field_simp [show X≠0 by linarith]
  rw [hc1,hc2,hc3,div_mul_div_comm,
    div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith [mul_nonneg (show 0≤X-100 by linarith) (show 0≤X by linarith)]

theorem nonneutral_six {s w A D : ℕ} {T : Finset ℕ} (hp : primeSupport T)
    (hs : 16 ≤ s) (he : Even s) (hm : s%10=6) (hw : 2*s≤w)
    (hA : A*(2^s+1)=2^s*2^w+1) (hd : A*demands T=D*primesProduct T)
    (hB : abundancy T<2) : D≠1 := by
  rintro rfl; rw [one_mul] at hd
  obtain ⟨heq,hlarge⟩ := neutral_size hp (by omega) hw hA hd hB
  have htail := slow_root_tail hp hs he hm hlarge (hd ▸ dvd_mul_left _ _)
  let X : ℚ := 2^s
  let L : ℚ := 2^w
  have hX : (65536:ℚ)≤X := by dsimp [X]; exact_mod_cast Nat.pow_le_pow_right (n:=2) (by decide) hs
  have hL : (65536:ℚ)≤L := by
    change (2:ℚ)^16≤2^w
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha : (A:ℚ)*(X+1)=X*L+1 := by dsimp [X,L]; exact_mod_cast hA
  change (A:ℚ)*abundancy T=L at heq
  change abundancy T < 1+63/(64*X) at htail
  have hdiff : 64*X*(abundancy T-1)<63 := by
    have hh := (lt_div_iff₀ (by linarith : 0<64*X)).mp
      (show abundancy T-1<63/(64*X) by linarith)
    linarith
  have hapos : 0<(A:ℚ) := by
    by_contra! H
    have h0 : (A:ℚ)=0 := le_antisymm H (by positivity)
    rw [h0,zero_mul] at ha
    nlinarith [mul_pos (show 0<X by linarith) (show 0<L by linarith)]
  have hb' : 64*X*(L-(A:ℚ)) < 63*A := by
    have hh := mul_lt_mul_of_pos_left hdiff hapos
    nlinarith only [hh,congrArg (fun z : ℚ => z*(64*X)) heq]
  have hlt := mul_lt_mul_of_pos_right hb' (show 0<X+1 by linarith)
  nlinarith only [hlt,congrArg (fun z : ℚ => z*(64*X)) ha,ha,hX,
    mul_nonneg (show 0≤X by linarith) (show 0≤L-65 by linarith)]

private theorem five_charge {h p j : ℕ} (hh : 16≤h) (he : Even h) (hp : p.Prime) (ho : Odd p)
    (hm : (h*p^j)%5=1 ∨ (h*p^j)%5=4) : requiresCore (layer h (p^(j+1))) := by
  let s := h*p^j
  have hs : 16 ≤ s := hh.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
  have he' : Even s := he.mul_right _
  change s%5=1 ∨ s%5=4 at hm
  rcases hm with h1|h4
  · have hs10 : s%10=6 := by obtain ⟨u,hu⟩ := he'; omega
    have hw : 2*s ≤ s*(p-1) := by
      rw [Nat.mul_comm 2 _]; apply Nat.mul_le_mul_left
      have := hp.two_le; obtain ⟨k,hk⟩ := ho; omega
    intro T hT D hD hB
    apply nonneutral_six hT hs he' hs10 hw _ hD hB
    have heq : s+s*(p-1)=h*p^(j+1) := by
      dsimp [s]; rw [pow_succ,← Nat.mul_assoc,Nat.add_comm,← Nat.mul_succ]
      congr 1; have := hp.pos; omega
    rw [← pow_add,heq]; exact prime_power_layer h hp ho j
  · apply prime_power_charges hh he hp ho
    intro hpr
    have hd : 5∣s+1 := by omega
    rcases (Nat.dvd_prime hpr).mp hd with H|H <;> omega

private theorem square_mod_five {x : ℕ} (hx : ¬5∣x) : x^2%5=1 ∨ x^2%5=4 := by
  have hlt := Nat.mod_lt x (by decide : 0<5)
  rw [pow_two,Nat.mul_mod]
  have hne : x%5≠0 := fun hh => hx (Nat.dvd_of_mod_eq_zero hh)
  generalize x%5=t at *
  interval_cases t <;> first | contradiction | decide

theorem first_layer_charges {v h p : ℕ} (hv : h=2^v) (hh : 16≤h) (hp : p.Prime)
    (ho : Odd p) : requiresCore (layer h p) := by
  have hvpos : v≠0 := by rintro rfl; simp at hv; omega
  have he : Even h := by rw [hv]; exact Even.pow_of_ne_zero (by decide : Even 2) hvpos
  rcases Nat.even_or_odd v with h|h
  · obtain ⟨u,hu⟩ := h
    have hh' : h=(2^u)^2 := by rw [hv,hu,pow_add,pow_two]
    have hm5 : h%5=1 ∨ h%5=4 := by
      rw [hh']; exact square_mod_five (fun hd => (by decide : ¬5∣2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd))
    simpa using (five_charge (j:=0) hh he hp ho (by simpa using hm5))
  · obtain ⟨u,hu⟩ := h
    have hm3 : h%3=2 := by
      rw [hv,show v=2*u+1 by omega,pow_succ,pow_mul]
      simpa [Nat.ModEq] using ((by decide : Nat.ModEq 3 (2^2) 1).pow u).mul_right 2
    have hn : ¬(h+1).Prime := by
      intro H; rcases (Nat.dvd_prime H).mp (show 3∣h+1 by omega) with h|h <;> omega
    simpa using (prime_power_charges (j:=0) hh he hp ho (by simpa using hn))

end Erdos1052.OddResidue

/- Separation of two disjoint groups in the prime-square core problem. -/

namespace Erdos1052.PrimeSquare

open Erdos1052.CoreBounds Erdos1052.Core625 Erdos1052.OddResidue

def rootExponents (S : Finset ℕ) : Finset ℕ :=
  (S.filter fun q => demand q=1).image fun q => (1+q).factorization 2

def loss (B : ℚ) : ℚ := 1-1/B

private theorem root_power {q : ℕ} (h : demand q=1) :
    2^(1+q).factorization 2=1+q := by
  have H := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  change 2^(1+q).factorization 2*demand q=1+q at H
  simpa [h] using H

private theorem root_member {S : Finset ℕ} {t : ℕ} (ht : t ∈ rootExponents S) :
    2^t-1 ∈ S := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hq
  rw [root_power hd]
  simpa using hs

private theorem root_odd {S : Finset ℕ} (hp : primeSupport S) (h3 : 3∉S)
    {t : ℕ} (ht : t∈rootExponents S) : 3≤t ∧ Odd t := by
  have hm := root_member ht
  have hprime := Nat.Prime.of_mersenne (p:=t) (by simpa [mersenne] using (hp _ hm).1)
  have hn : t≠2 := by rintro rfl; exact h3 (by simpa using hm)
  exact ⟨by have := hprime.two_le; omega, hprime.odd_of_ne_two hn⟩

private theorem root_bound {S : Finset ℕ} {D : ℕ} (hp : primeSupport S) (hD : D≠0)
    (hd : demands S ∣ D*primesProduct S) :
    abundancy S ≤ weightProd 1 D * ∏ t∈rootExponents S, mersenneFactor t := by
  have H := compatible_weight_bound S demand (x:=1) (by decide) hD
    (fun q hq => ⟨(hp q hq).1,(hp q hq).1.one_lt,Nat.ordCompl_pos 2 (by omega),
      twice_oddPart_shift_le ((hp q hq).1.odd_of_ne_two (hp q hq).2)⟩) hd
  let R := S.filter fun q => demand q=1
  let e := fun q : ℕ => (1+q).factorization 2
  have he (q : ℕ) (hq : q∈R) : 2^e q=1+q := root_power (Finset.mem_filter.mp hq).2
  have hinj : Set.InjOn e R := by
    intro q hq r hr hh
    have hq' := he q hq
    rw [show e q=e r from hh, he r hr] at hq'
    omega
  have hfactor (q : ℕ) (hq : q∈R) : pathBound q=mersenneFactor (e q) := by
    have HH : (2:ℚ)^e q=1+q := by exact_mod_cast he q hq
    unfold pathBound mersenneFactor; rw [HH]; congr 1 <;> ring
  change abundancy S ≤ weightProd 1 D * ∏ t∈R.image e, mersenneFactor t
  rw [Finset.prod_image hinj, ←Finset.prod_congr rfl hfactor]
  simpa only [R, Finset.prod_filter, abundancy, gain] using H

private theorem one_le_abund (S : Finset ℕ) : 1≤abundancy S :=
  Finset.one_le_prod fun q _ => gain_one_le q

private theorem lower_loss {S : Finset ℕ} (hp : primeSupport S) {t : ℕ}
    (ht : t∈rootExponents S) : 1/(2:ℚ)^t ≤ loss (abundancy S) := by
  let q := 2^t-1
  have hq : q∈S := root_member ht
  have hpos : (0:ℚ)<q := by exact_mod_cast (hp q hq).1.pos
  have hu : (2:ℚ)^t=1+q := by
    exact_mod_cast (show 2^t=1+q by dsimp [q]; have := Nat.two_pow_pos t; omega)
  have hi := one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (gain_one_le q)) (gain_le_total hq)
  have he : 1/(2:ℚ)^t=1-1/gain q := by rw [hu]; unfold gain; field_simp; ring
  unfold loss; rw [he]; linarith

private theorem upper_loss {S : Finset ℕ} {D t : ℕ} (hp : primeSupport S)
    (hD : D≠0) (hd : demands S ∣ D*primesProduct S) (ht : 3≤t)
    (hm : ∀ j∈rootExponents S, t+2≤j ∧ Odd j) :
    loss (abundancy S) ≤ loss (weightProd 1 D)+(2/3)*(1/(2:ℚ)^t) := by
  have hw := (weightProd_bounds (by decide : 1≤1) D).1
  have hb := (root_bound hp hD hd).trans (mul_le_mul_of_nonneg_left
    (odd_roots_product _ (by omega) hm) (zero_le_one.trans hw))
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_abund S)
  have hpw : (8:ℚ)≤2^t := (by exact pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ht)
  have ht' : oddTail (t+2)= (3*(2:ℚ)^t)/(3*2^t-2) := by
    unfold oddTail
    rw [pow_add,show (2:ℚ)^2=4 by norm_num]
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    ring
  rw [ht'] at hb
  have hi := one_div_le_one_div_of_le hpos hb
  let W := weightProd 1 D
  let X : ℚ := 2^t
  change 1 /(W*(3*X/(3*X-2))) ≤ 1/abundancy S at hi
  change 1≤W at hw
  change 8≤X at hpw
  have heq : 1 /(W*(3*X/(3*X-2)))=1/W-(2/3)*(1/X)/W := by field_simp
  rw [heq] at hi
  have hcor : (2/3)*(1/X)/W≤(2/3)*(1/X) := by
    apply div_le_self (by positivity) hw
  change 1-1/abundancy S≤1-1/W+(2/3)*(1/X)
  linarith

/-- The least Mersenne start separates the two reciprocal losses, with a
correction for the prime factors available to the smaller group. -/
theorem separated_groups {S T : Finset ℕ} {D E : ℕ} (hD : D≠0) (hE : E≠0)
    (hS : primeSupport S) (hT : primeSupport T) (hs3 : 3∉S) (ht3 : 3∉T)
    (hdis : Disjoint S T) (hs : demands S∣D*primesProduct S) (ht : demands T∣E*primesProduct T) :
    loss (abundancy S)≤loss (weightProd 1 D)+(2/3)*loss (abundancy T) ∨
      loss (abundancy T)≤loss (weightProd 1 E)+(2/3)*loss (abundancy S) := by
  let K := rootExponents S ∪ rootExponents T
  rcases K.eq_empty_or_nonempty with he|hne
  · have hR : rootExponents S=∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun q hq => Finset.notMem_empty q ((he ▸ Finset.mem_union_left (rootExponents T) hq) : q∈(∅:Finset ℕ)))
    have hb := root_bound hS hD hs
    rw [hR,Finset.prod_empty,mul_one] at hb
    have hu := one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (one_le_abund S)) hb
    have H : 1/abundancy T≤1 := (div_le_one (by linarith [one_le_abund T])).mpr (one_le_abund T)
    left; unfold loss; linarith
  let t := K.min' hne
  have hmem : t∈rootExponents S ∨ t∈rootExponents T := Finset.mem_union.mp (K.min'_mem hne)
  have hsep {U V : Finset ℕ} (hup : primeSupport U) (hu3 : 3∉U)
      (hd' : Disjoint U V) (hv' : t∈rootExponents V)
      (hodd : Odd t) (hsub : rootExponents U ⊆ K) :
      ∀ j∈rootExponents U, t+2≤j ∧ Odd j := by
    intro j hj
    have hle : t≤j := K.min'_le _ (hsub hj)
    have hne' : j≠t := by
      rintro rfl
      exact Finset.disjoint_left.mp hd' (root_member hj) (root_member hv')
    have hjo := (root_odd hup hu3 hj).2
    refine ⟨?_,hjo⟩
    obtain ⟨m,hm⟩ := hodd; obtain ⟨n,hn⟩ := hjo; omega
  rcases hmem with hh|hh
  · right
    have ho := root_odd hS hs3 hh
    have he := upper_loss hT hE ht ho.1
      (hsep hT ht3 hdis.symm hh ho.2 Finset.subset_union_right)
    linarith [lower_loss hS hh]
  · left
    have ho := root_odd hT ht3 hh
    have he := upper_loss hS hD hs ho.1
      (hsep hS hs3 hdis hh ho.2 Finset.subset_union_left)
    linarith [lower_loss hT hh]

theorem competing_losses {S T : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hS : primeSupport S) (hT : primeSupport T) (hs3 : 3∉S) (ht3 : 3∉T)
    (hdis : Disjoint S T) (hs : demands S∣primesProduct S) (ht : demands T∣p*primesProduct T) :
    loss (abundancy S)≤(2/3)*loss (abundancy T) ∨
      loss (abundancy T)≤1/(p:ℚ)+(2/3)*loss (abundancy S) := by
  have hwp : loss (weightProd 1 p)=1/(p:ℚ) := by
    have hp' : (1:ℚ)<p := by exact_mod_cast hp.one_lt
    rw [weightProd_prime _ hp,weight,if_neg (by have := hp.one_lt; omega)]
    unfold loss; field_simp; ring
  have hws : loss (weightProd 1 1)=0 := by norm_num [weightProd,loss]
  simpa only [hwp,hws,zero_add] using
    separated_groups (by decide : (1:ℕ)≠0) hp.ne_zero hS hT hs3 ht3 hdis (by simpa using hs) ht

theorem close_to_power {p u Y Z V A : ℚ} (hp : 0<p) (hu : 0<u) (hY : u≤Y)
    (hZ : Y<Z) (hv : V=p/u/(1+1/Y)) (ha : A=p/u*(1+1/Y)/(1+1/Z))
    (h : loss V≤(2/3)*loss A ∨ loss A≤1/p+(2/3)*loss V) : p-u≤5 := by
  have hY0 := lt_of_lt_of_le hu hY
  have hZ0 := hY0.trans hZ
  let d := (p-u)/p
  have hor : (u/p)/Y≤1/p := by
    apply (div_le_iff₀ hY0).mpr
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right hY hp.le
  have hv' : loss V=d-(u/p)/Y := by rw [hv]; unfold loss d; field_simp; ring
  have hadd : loss A=d+(u/p)*((Z-Y)/(Z*(Y+1))) := by
    rw [ha]; unfold loss d
    field_simp
    ring
  have hpos : 0≤(Z-Y)/(Z*(Y+1)) := div_nonneg (by linarith) (by positivity)
  have hlimit : (Z-Y)/(Z*(Y+1))≤1/Y := by
    apply (div_le_div_iff₀ (by positivity) hY0).mpr
    nlinarith [sq_nonneg Y]
  have hmax : (u/p)*((Z-Y)/(Z*(Y+1)))≤(u/p)/Y := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hlimit (show 0≤u/p by positivity)
  have hmin : 0≤(u/p)*((Z-Y)/(Z*(Y+1))) := mul_nonneg (by positivity) hpos
  have hVlo : d-1/p≤loss V := by linarith only [hv',hor]
  have hVhi : loss V≤d := by linarith only [hv',show 0≤(u/p)/Y by positivity]
  have hAlo : d≤loss A := by linarith only [hadd,hmin]
  have hAhi : loss A≤d+1/p := by linarith only [hadd,hmax,hor]
  have hfinal : d≤5*(1/p) := by
    rcases h with h|h <;> linarith only [h,hVlo,hVhi,hAlo,hAhi,show 0≤1/p by positivity]
  have hd : d≤5/p := by simpa only [mul_one_div] using hfinal
  exact (div_le_div_iff_of_pos_right hp).mp hd

private theorem dyadic_unique {B R : ℚ} {j k : ℕ} (hB : 1≤B ∧ B<2)
    (hR : 1≤R ∧ R<2) (he : B*2^j=R*2^k) : B=R := by
  have impossible {X Y : ℚ} {a b : ℕ} (hX : 1≤X) (hY : Y<2) (hab : a<b) :
      Y*2^a < X*2^b := by
    calc Y*2^a < 2*2^a := mul_lt_mul_of_pos_right hY (by positivity)
         _ = (2:ℚ)^(a+1) := by rw [pow_succ]; ring
         _ ≤ 2^b := pow_le_pow_right₀ (by norm_num) hab
         _ ≤ X*2^b := le_mul_of_one_le_left (by positivity) hX
  rcases lt_trichotomy j k with hj|rfl|hk
  · exact False.elim ((impossible hR.1 hB.2 hj).ne he)
  · exact mul_right_cancel₀ (by positivity : (2:ℚ)^j≠0) he
  · exact False.elim ((impossible hB.1 hR.2 hk).ne he.symm)

private theorem group_value {S : Finset ℕ} {m D : ℕ} (hp : primeSupport S)
    (hd : m*demands S=D*primesProduct S) :
    (m:ℚ)*abundancy S=(2:ℚ)^twoCount S*D := by
  have h : (m:ℚ)*(demands S:ℚ)=(D:ℚ)*(primesProduct S:ℚ) := by exact_mod_cast hd
  have hz : primesProduct S≠0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hp q hq).1.ne_zero
  apply mul_right_cancel₀ (by exact_mod_cast hz : (primesProduct S:ℚ)≠0)
  rw [mul_assoc,abundancy_cross hp,shifted_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linear_combination ((2:ℚ)^twoCount S)*h

private theorem window {p k h : ℕ} (hl : 2^k<p) (hu : p<2^(k+1)) (hh : 4≤h)
    (hf : p≤2^h+1) : 2^k≤2^h ∧ p*(2^h+1)<2*2^k*2^h := by
  have hY : 16≤2^h := Nat.pow_le_pow_right (n:=2) (by decide) hh
  constructor
  · omega
  rw [pow_succ] at hu
  by_cases hc : k<h
  · have hU := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1≤h by omega)
    rw [pow_succ] at hU
    nlinarith [Nat.mul_le_mul (show p+1≤2*2^k by omega) (le_refl (2^h))]
  · have hmid := Nat.pow_le_pow_right (n:=2) (by decide) (show h≤k by omega)
    have he : p=2^h+1 := by omega
    nlinarith [Nat.mul_le_mul hmid (le_refl (2^h)),Nat.mul_le_mul (show 3≤2^h by omega) (le_refl (2^h))]

private theorem ratio_ranges {P U Y Z : ℚ} (hU : 0<U) (hP : U+1≤P)
    (hUY : U≤Y) (hZ : Y<Z) (hP2 : P<2*U) (hw : P*(Y+1)<2*U*Y) :
    (1≤P/U/(1+1/Y) ∧ P/U/(1+1/Y)<2) ∧
    (1≤P/U*(1+1/Y)/(1+1/Z) ∧ P/U*(1+1/Y)/(1+1/Z)<2) := by
  have hY := hU.trans_le hUY
  have hZ0 := hY.trans hZ
  have hx : 1≤P/U := (one_le_div hU).mpr (by linarith)
  have hB : 0<1+1/Y := by positivity
  have hB' : 0<1+1/Z := by positivity
  have hv : 1+1/Y≤P/U := by
    apply (le_div_iff₀ hU).mpr
    have e : (1+1/Y)*U=U+U/Y := by ring
    rw [e]
    linarith [(div_le_one hY).mpr hUY]
  have hsmall : P/U*(1+1/Y)<2 := by
    apply (lt_of_mul_lt_mul_right (a:=U*Y) _ (by positivity))
    calc P/U*(1+1/Y)*(U*Y) = P*(Y+1) := by field_simp
         _ < 2*(U*Y) := by linarith
  refine ⟨⟨(one_le_div hB).mpr hv,(div_lt_iff₀ hB).mpr ?_⟩,
    ⟨(one_le_div hB').mpr ?_,(div_lt_iff₀ hB').mpr ?_⟩⟩
  · have hu := (div_lt_iff₀ hU).mpr (show P<2*U from hP2)
    linarith [show 0<1/Y by positivity]
  · have hInv := one_div_le_one_div_of_le hY hZ.le
    exact (show 1+1/Z≤1+1/Y by linarith).trans (le_mul_of_one_le_left hB.le hx)
  · linarith [show 0<1/Z by positivity]

/-- The balance for the neutral Fermat cofactor and the group using p
determines both abundancies, including their powers of two. -/
theorem square_ratios {S T : Finset ℕ} {p k h b V A : ℕ}
    (hS : primeSupport S) (hT : primeSupport T) (hBS : abundancy S<2) (hBT : abundancy T<2)
    (hl : 2^k<p) (hu : p<2^(k+1)) (hh : 4≤h) (hb : 1<b)
    (hV : p*V=2^h+1) (hA : A*(2^h+1)=2^(h*b)+1)
    (hs : V*demands S=primesProduct S) (ht : A*demands T=p*primesProduct T) :
    abundancy S=(p:ℚ)/2^k/(1+1/2^h) ∧
    abundancy T=(p:ℚ)/2^k*(1+1/2^h)/(1+1/2^(h*b)) := by
  have hp0 : 0<p := by omega
  have hdiv : p∣2^h+1 := ⟨V,hV.symm⟩
  have hbound := window hl hu hh (Nat.le_of_dvd (by positivity) hdiv)
  have hN : h<h*b := by nlinarith [Nat.mul_le_mul (le_refl h) (show 2≤b by omega)]
  have hZ : (2:ℚ)^h<2^(h*b) := pow_lt_pow_right₀ (by norm_num) hN
  have hP : 0<(p:ℚ) := by exact_mod_cast hp0
  have hbound' : (p:ℚ)*((2:ℚ)^h+1)<2*2^k*2^h := by exact_mod_cast hbound.2
  have hp2 : (p:ℚ)<2*2^k := by rw [pow_succ] at hu; exact_mod_cast (by omega : p<2*2^k)
  have hr := ratio_ranges (by positivity : (0:ℚ)<2^k) (by exact_mod_cast (show 2^k+1≤p by omega))
    (by exact_mod_cast hbound.1) hZ hp2 hbound'
  have vp : (p:ℚ)*V=(2:ℚ)^h+1 := by exact_mod_cast hV
  have ap : (A:ℚ)*((2:ℚ)^h+1)=(2:ℚ)^(h*b)+1 := by exact_mod_cast hA
  have ss := group_value hS (D:=1) (by simpa using hs)
  have ts := group_value hT ht
  rw [Nat.cast_one,mul_one] at ss
  constructor
  · apply dyadic_unique (j:=h) (k:=twoCount S+k) ⟨one_le_abund S,hBS⟩ hr.1
    rw [pow_add]
    field_simp
    linear_combination p*ss - abundancy S*vp
  · apply dyadic_unique (j:=h*b) (k:=twoCount T+k+h) ⟨one_le_abund T,hBT⟩ hr.2
    rw [pow_add,pow_add]
    field_simp
    linear_combination ((2:ℚ)^h+1)*ts - abundancy T*ap

theorem short_gap_forces_Fermat {p k v : ℕ} (hp : 5<p) (hv : 4≤v)
    (hl : 2^k<p) (hu : p<2^(k+1)) (hd : 2^(v+1)∣p-1) (hgap : p-2^k≤5) :
    p=2^k+1 := by
  have hbase : 32≤2^(v+1) := Nat.pow_le_pow_right (n:=2) (by decide) (show 5≤v+1 by omega)
  have hle := Nat.le_of_dvd (by omega : 0<p-1) hd
  have hvk : v+1≤k := by
    by_contra! hh
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1≤v+1 by omega)
    omega
  have hd' : 2^(v+1)∣p-1-2^k := Nat.dvd_sub hd (pow_dvd_pow 2 hvk)
  by_contra h
  have := Nat.le_of_dvd (by omega : 0<p-1-2^k) hd'
  omega

theorem five_divides_Fermat_square {p k : ℕ} (hp : p.Prime) (hp5 : 5<p)
    (he : p=2^k+1) : 5∣p^2+1 := by
  have hmod (m : ℕ) (h : Nat.ModEq m (2^4) 1) : Nat.ModEq m (2^k) (2^(k%4)) := by
    conv_lhs => rw [show k=4*(k/4)+k%4 by omega,pow_add,pow_mul]
    simpa using (h.pow (k/4)).mul_right (2^(k%4))
  have h3 := hmod 3 (by decide)
  have h5 := hmod 5 (by decide)
  have hu : ¬3∣p := by intro hh; rcases (Nat.dvd_prime hp).mp hh with h|h <;> omega
  have hv : ¬5∣p := by intro hh; rcases (Nat.dvd_prime hp).mp hh with h|h <;> omega
  have hc := Nat.mod_lt k (by decide : 0<4)
  interval_cases hk : k%4 <;> norm_num [Nat.ModEq] at h3 h5
  · obtain ⟨q,hq⟩ : 5∣p-2 := by omega
    have hh : p=5*q+2 := by omega
    rw [hh]
    exact ⟨5*q^2+4*q+1,by ring⟩
  all_goals omega

/-- The prime-square arithmetic balance is incompatible with an odd
multiplier greater than one under the sparse Fermat-order and support conditions. -/
theorem prime_square_group_exclusion {S T : Finset ℕ} {p k v h b V A : ℕ}
    (hp : p.Prime) (hp5 : 5<p) (hf : ¬5∣p^2+1) (hv : 4≤v) (hh : h=2^v)
    (ho : 2^(v+1)∣p-1) (hl : 2^k<p) (hu : p<2^(k+1)) (hb : 1<b)
    (hV : p*V=2^h+1) (hA : A*(2^h+1)=2^(h*b)+1)
    (hS : primeSupport S) (hT : primeSupport T) (hs3 : 3∉S) (ht3 : 3∉T)
    (hdis : Disjoint S T) (hBS : abundancy S<2) (hBT : abundancy T<2)
    (hs : V*demands S=primesProduct S) (ht : A*demands T=p*primesProduct T) : False := by
  have hlarge : 16≤h := hh ▸ Nat.pow_le_pow_right (n:=2) (by decide) hv
  obtain ⟨hsv,hta⟩ := square_ratios hS hT hBS hBT hl hu (by omega) hb hV hA hs ht
  have hs' : demands S∣primesProduct S := hs ▸ dvd_mul_left _ _
  have ht' : demands T∣p*primesProduct T := ht ▸ dvd_mul_left _ _
  have sep := competing_losses hp hS hT hs3 ht3 hdis hs' ht'
  have hd : p∣2^h+1 := ⟨V,hV.symm⟩
  have hwin := window hl hu (by omega) (Nat.le_of_dvd (by positivity) hd)
  have hz : (2:ℚ)^h<2^(h*b) := pow_lt_pow_right₀ (by norm_num)
    (by nlinarith [Nat.mul_le_mul (le_refl h) (show 2≤b by omega)] : h<h*b)
  have hgap := close_to_power (by exact_mod_cast hp.pos : (0:ℚ)<p) (by positivity : (0:ℚ)<2^k)
    (by exact_mod_cast hwin.1) hz hsv hta sep
  have ha : (p:ℚ)≤2^k+5 := by linarith
  have han : p≤2^k+5 := by exact_mod_cast ha
  exact hf (five_divides_Fermat_square hp hp5 (short_gap_forces_Fermat hp5 hv hl hu ho (by omega)))

open Erdos1052.OddExponent Erdos1052.DistinctFactors

private theorem subgroup_le {U S : Finset ℕ} (h : U⊆S) : abundancy U≤abundancy S :=
  Finset.prod_le_prod_of_subset_of_one_le h (fun q _ => zero_le_one.trans (gain_one_le q))
    (fun q _ _ => gain_one_le q)

private theorem odd_quotient_charged {h v b : ℕ} (hv : h=2^v) (hh : 16≤h)
    (hb : Odd b) (hb1 : 1<b) :
    ∃ A, A*(2^h+1)=2^(h*b)+1 ∧ requiresCore A := by
  obtain ⟨r,hr,hrb⟩ := Nat.exists_prime_and_dvd (by omega : b≠1)
  have hd := independent_layers h hb odd_one (one_dvd b) {r} (by
    intro q hq
    obtain rfl := Finset.mem_singleton.mp hq
    exact ⟨hrb,fun h => hr.ne_one (Nat.dvd_one.mp h)⟩)
  simp only [Finset.prod_singleton,mul_one] at hd
  obtain ⟨j,hj⟩ := hd
  refine ⟨layer h r*j,by rw [hj]; ac_rfl,?_⟩
  intro S hp D hbal hB h1
  subst D
  obtain ⟨T,U,d,e,_,hunion,hde,ht,_⟩ := split_support S hp hbal
  have hT : T⊆S := hunion ▸ Finset.subset_union_left
  exact first_layer_charges hv hh hr (hb.of_dvd_nat hrb) T (fun q hq => hp q (hT hq)) d ht
    ((subgroup_le hT).trans_lt hB) (by simpa using (Nat.dvd_one.mp (show d∣1 from ⟨e,hde.symm⟩)))

private theorem five_forces_three {S : Finset ℕ} {m D : ℕ} (hp : primeSupport S)
    (hD : ¬3∣D) (he : m*demands S=D*primesProduct S) (h5 : 5∈S) : 3∈S := by
  have h3 : (3:ℕ).Prime := by decide
  have hd : 3∣demands S := by
    have h : demand 5=3 := by
      change oddPart (2^1*3)=3
      rw [show oddPart (2^1*3)=oddPart 3 from Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
      exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (.inr (by decide))
    exact h ▸ Finset.dvd_prod_of_mem demand h5
  have hprod := (h3.dvd_mul.mp (he ▸ dvd_mul_of_dvd_right hd m)).resolve_left hD
  obtain ⟨q,hq,hq'⟩ := ((Nat.prime_iff.mp h3).dvd_finsetProd_iff id).mp hprod
  simpa only [((Nat.prime_dvd_prime_iff_eq h3 (hp q hq).1).mp hq').symm] using hq

private theorem three_five_bound {S : Finset ℕ} (h3 : 3∈S) (h5 : 5∈S) :
    (8/5:ℚ)≤abundancy S := by
  have sub : ({3,5}:Finset ℕ)⊆S := fun q hq => by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl <;> assumption
  exact (by norm_num [abundancy,gain] : (8/5:ℚ)=abundancy {3,5}).le.trans (subgroup_le sub)

private theorem small_groups {x Y Z V A : ℚ} (hx : 0<x) (hY : 32≤Y)
    (hZ : Y<Z) (hv : V=x/(1+1/Y)) (ha : A=x*(1+1/Y)/(1+1/Z))
    (hb : V*A<2) : V<8/5 ∧ A<8/5 := by
  have Ypos : 0<Y := by linarith
  have Zpos : 0<Z := by linarith
  have h32 : 1/Z≤1/32 := one_div_le_one_div_of_le (by norm_num) (hY.trans hZ.le)
  have h32' : 1/Y≤1/32 := one_div_le_one_div_of_le (by norm_num) hY
  have he : V*A=x^2/(1+1/Z) := by rw [hv,ha]; field_simp
  rw [he,div_lt_iff₀ (by positivity)] at hb
  have hx' : x<3/2 := by nlinarith [sq_nonneg (x-3/2)]
  have hV : V≤x := by rw [hv]; exact div_le_self hx.le (by linarith [show 0≤1/Y by positivity])
  have hA : A≤x*(1+1/Y) := by
    rw [ha]; exact div_le_self (by positivity) (by linarith [show 0≤1/Z by positivity])
  have hu := mul_le_mul h32' hx'.le hx.le (by norm_num : (0:ℚ)≤1/32)
  constructor <;> nlinarith

/-- Starting from the full odd-part balance for a prime square, the sparse
hypotheses force the entire odd multiplier to equal one. -/
theorem prime_square_odd_part {S : Finset ℕ} {p v h b C : ℕ}
    (hp : p.Prime) (hp5 : 5<p) (hf : ¬5∣p^2+1) (hv : 4≤v) (hh : h=2^v)
    (ho : 2^(v+1)∣p-1) (hF : p∣2^h+1) (hb : Odd b)
    (hS : primeSupport S) (h5 : 5∈S) (hB : abundancy S<2)
    (hbal : C*(2^(h*b)+1)*demands S=p^2*primesProduct S) : b=1 := by
  by_contra hn
  have hb1 : 1<b := by have := hb.pos; omega
  have hh16 : 16≤h := hh ▸ Nat.pow_le_pow_right (n:=2) (by decide) hv
  obtain ⟨A,hA,hcharge⟩ := odd_quotient_charged hh hh16 hb hb1
  obtain ⟨V,hV'⟩ := hF
  have he : A*(V*C)*demands S=p*primesProduct S := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc p*(A*(V*C)*demands S) = C*(A*(p*V))*demands S := by ring
         _ = p^2*primesProduct S := by rwa [←hV',hA]
         _ = p*(p*primesProduct S) := by ring
  obtain ⟨T,W,d,e,hd,hTW,hde,ht,hw⟩ := split_support S hS he
  have hT : T⊆S := hTW ▸ Finset.subset_union_left
  have hW : W⊆S := hTW ▸ Finset.subset_union_right
  have hTp : primeSupport T := fun q hq => hS q (hT hq)
  have hWp : primeSupport W := fun q hq => hS q (hW hq)
  have hd1 := hcharge T hTp d ht ((subgroup_le hT).trans_lt hB)
  have hdp := ((Nat.dvd_prime hp).mp (show d∣p from ⟨e,hde.symm⟩)).resolve_left hd1
  subst d
  have he1 : e=1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hde : p*e=p*1)
  subst e
  obtain ⟨U,K,i,j,hdis,hUK,hij,hu,hc⟩ := split_support W hWp hw
  have hi : i=1 := Nat.dvd_one.mp ⟨j,hij.symm⟩
  subst i
  have hj : j=1 := by simpa using hij
  subst j
  have hU : U⊆W := hUK ▸ Finset.subset_union_left
  have hK : K⊆W := hUK ▸ Finset.subset_union_right
  have hUp : primeSupport U := fun q hq => hWp q (hU hq)
  have hKp : primeSupport K := fun q hq => hWp q (hK hq)
  have huv : V*demands U=primesProduct U := by simpa using hu
  let k := Nat.log 2 p
  have hupp : p<2^(k+1) := Nat.lt_pow_succ_log_self (by decide) p
  have hlo : 2^k<p := by
    refine lt_of_le_of_ne (Nat.pow_log_le_self 2 hp.ne_zero) ?_
    intro hh'
    have h2 : 2∣p := by
      rw [←hh']; exact dvd_pow_self 2 (by intro h0; rw [h0, pow_zero] at hh'; omega)
    exact (hp.odd_of_ne_two (by omega)).not_two_dvd_nat h2
  have huB := (subgroup_le (hU.trans hW)).trans_lt hB
  have htB := (subgroup_le hT).trans_lt hB
  obtain ⟨ru,rt⟩ := square_ratios hUp hTp huB htB hlo hupp (by omega) hb1 hV'.symm hA huv ht
  have dut : Disjoint U T := hd.symm.mono_left hU
  have total : abundancy U*abundancy T<2 := by
    have h := (subgroup_le (Finset.union_subset (hU.trans hW) hT)).trans_lt hB
    simpa only [abundancy,Finset.prod_union dut] using h
  have hY : (32:ℚ)≤2^h := (by exact pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : 5≤h))
  have hZ : (2:ℚ)^h<2^(h*b) := pow_lt_pow_right₀ (by norm_num)
    (by nlinarith [Nat.mul_le_mul (le_refl h) (show 2≤b by omega)] : h<h*b)
  have hx : (0:ℚ)<p/2^k := div_pos (by exact_mod_cast hp.pos) (by positivity)
  have ⟨us,ts⟩ := small_groups hx
    hY hZ ru rt total
  have np : ¬3∣p := by intro H; rcases (Nat.dvd_prime hp).mp H with h|h <;> omega
  have t5 : 5∉T := fun H => (three_five_bound (five_forces_three hTp np ht H) H).not_gt ts
  have u5 : 5∉U := fun H => (three_five_bound (five_forces_three hUp (by decide) hu H) H).not_gt us
  have k5 : 5∈K := by
    rw [←hTW,Finset.mem_union] at h5
    have hw5 := h5.resolve_left t5
    rw [←hUK,Finset.mem_union] at hw5
    exact hw5.resolve_left u5
  have k3 := five_forces_three hKp (by decide) hc k5
  exact prime_square_group_exclusion hp hp5 hf hv hh ho hlo hupp hb1 hV'.symm hA
    hUp hTp (fun H => Finset.disjoint_left.mp hdis H k3)
    (fun H => Finset.disjoint_left.mp hd H (hK k3)) dut huB htB huv ht

end Erdos1052.PrimeSquare
namespace SingleCoreFermat
open SingleCoreProduct
variable {a c z : ℕ} {S : Finset ℕ} (h : Data a c z S)
include h

theorem core_factor {q : ℕ} (qp : q.Prime) (q2 : q≠2) (qz : q≠z) (hit : q∣c+1) : q∈S :=
  (facts h.simple (Kcond h) h.balance).2.2.2.2.2.2.1 q qp q2 (by simpa using qz) hit

end SingleCoreFermat
namespace SingleCoreFermat
open SingleCoreProduct
variable {a c z : ℕ} {S : Finset ℕ} (h : Data a c z S)
include h

theorem five_not_core_shift (cm : c%12=1) (zc : z∣c) : ¬5∣c+1 := by
  intro five
  have ten : 10∣c+1 := by omega
  obtain ⟨k,hk⟩ := ten
  have ko : ¬2∣k := by omega
  have ki : k%3=2 := by omega
  obtain ⟨q,qp,qk,qi⟩ := exists_prime_mod3 k ki
  have q0 : q≠2 := fun eq => ko (eq ▸ qk)
  have kd : k∣c+1 := ⟨10,by simpa only [Nat.mul_comm] using hk⟩
  have qz : q≠z := by
    rintro rfl
    exact qp.not_dvd_one ((Nat.dvd_add_right zc).mp (qk.trans kd))
  have qs := core_factor h qp q0 qz (qk.trans kd)
  rw [inert_simple_is_five h qs qi] at qk
  have sq : 5*5∣c+1 := by omega
  have zlo := h.threshold
  apply S_sq h.simple (Kcond h) h.balance (by decide : Nat.Prime 5) (by decide) (by simp; omega)
  exact (sq.mul_left _).mul_right _

theorem square_five_free (c2 : c=z^2) : ¬5∣c+1 := by
  have zlo := h.threshold
  have odd := h.prime.odd_of_ne_two (by omega)
  have qm := (conditions h).2.2.1
  obtain ⟨k,od⟩ := odd
  have res : z%12=5 ∨ z%12=11 := by omega
  apply five_not_core_shift h
  · rw [c2,pow_two,Nat.mul_mod]
    rcases res with r|r <;> rw [r] <;> decide
  · rw [c2,pow_two]
    exact dvd_mul_right _ _

theorem even_core_exponent {e : ℕ} (form : c=z^e) : Even e := by
  by_contra no
  have eo := Nat.not_even_iff_odd.mp no
  have div := eo.nat_add_dvd_pow_add_pow z 1
  rw [one_pow,←form] at div
  have zm := (conditions h).2.2.1
  exact (conditions h).2.2.2.2 ((show 3∣z+1 by omega).trans div)

end SingleCoreFermat
namespace SingleCoreFermat
open Erdos1052.CoreBounds Erdos1052.Core625 Erdos1052.OddExponent Erdos1052.PrimeSquare

theorem square_binary_exponent {a c z : ℕ} {S : Finset ℕ} (h : Data a c z S)
    (c2 : c=z^2) (outside : ∀ p∈S, ¬p∣2^a*c) :
    a=2^(a.factorization 2) ∧ 2*a∣z-1 := by
  have ap := h.exponent
  have zl := h.threshold
  have od := h.prime.odd_of_ne_two (by omega)
  have co : Odd c := by rw [c2]; exact od.pow
  have card : c.primeFactors.card=1 := by
    rw [c2,Nat.primeFactors_prime_pow (by decide : (2:ℕ)≠0) h.prime]
    simp
  have src := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1.u_eq_mul_of_single_pow co card (by omega : 5≤a)
  dsimp only at src
  have ubal : sigmaU (2^a*c)*shifted S=2*(2^a*c)*primesProduct S := by
    unfold sigmaU shifted primesProduct
    rw [src]
    simpa only [Nat.add_comm 1,pow_succ',Nat.mul_assoc] using h.balance
  obtain ⟨simple,_,ab,oddBalance⟩ := normalize (by omega : 0<a) co co.pos.ne'
    (fun p ps => ⟨(h.simple p ps).1,outside p ps⟩) ubal
  obtain ⟨v,index,vl,_,zf⟩ := fermat_index h
  have v4 : 4≤v := by
    by_contra! no
    interval_cases v
    · have := Nat.le_of_dvd (by decide : 0<F 2) zf
      change z≤17 at this
      omega
    · have := Nat.le_of_dvd (by decide : 0<F 3) zf
      change z≤257 at this
      omega
  have order := order_divides h zf
  let b := a/2^v
  have form : 2^v*b=a := by
    simpa only [b,index] using Nat.ordProj_mul_ordCompl_eq_self a 2
  have bo : Odd b := Nat.not_even_iff_odd.mp fun he =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : a≠0) (by simpa only [b,index] using even_iff_two_dvd.mp he)
  have free : ¬5∣z^2+1 := c2 ▸ square_five_free h c2
  have exactOne := prime_square_odd_part (p:=z) (h:=2^v) h.prime (by omega) free v4 rfl
    order zf bo simple (five_simple h) ab (show _*(2^(2^v*b)+1)*demands S=z^2*primesProduct S by
      rw [form,←c2]
      exact oddBalance)
  rw [exactOne,mul_one] at form
  refine ⟨index ▸ form.symm,?_⟩
  rw [←form]
  simpa only [pow_succ'] using order

end SingleCoreFermat
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2.H3 := by
  intro z e a S zp hi ep age simple outside eq
  have ss : ∀ p : ℕ,p.Prime → p∣z^e → p=z := fun p pp pd =>
    (Nat.prime_dvd_prime_iff_eq pp zp).mp (pp.dvd_of_dvd_pow pd)
  have data : SingleCoreFermat.Data a (z^e) z S :=
    ⟨zp,hi,Nat.pow_le_pow_right zp.pos ep,ss,simple,eq,age⟩
  refine ⟨SingleCoreFermat.even_core_exponent data rfl,?_⟩
  intro es
  exact (SingleCoreFermat.square_binary_exponent data (by rw [es]) outside).2
