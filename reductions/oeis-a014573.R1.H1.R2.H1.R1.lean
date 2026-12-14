import OMAReductions.R_oeis_a014573_R1_H1_R2
import Mathlib

-- Reduction oeis-a014573.R1.H1.R2.H1.R1 of step oeis-a014573.R1.H1.R2.H1
-- Credit: @EN1AK

/-!
The extra squares 25 and 169 generate the primes 31 and 79.  If either is
not squared, the Carmichael--Klee exchange gives a partner (H1).  Otherwise
both enrich the usual finite generating set.  H2 and H3 are the two purely
arithmetic closure alternatives, according to the power of three dividing x.
-/

namespace OMA.R_oeis_a014573_R1_H1_R2_H1_R1

theorem phi_mul_dvd {a c : ℕ} (ha : 0 < a) (h : a ∣ c) :
    (a * c).totient = a * c.totient := by
  have hh := Nat.totient_gcd_mul_totient_mul a c
  rw [Nat.gcd_eq_left h, mul_assoc] at hh
  simpa [(Nat.totient_pos.mpr ha).ne', mul_comm] using hh

theorem force_square {x a b c : ℕ} (hx : 0 < x)
    (U : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x)
    (hp : (a + 1).Prime) (he : x = b * c) (hne : b ≠ a + 1)
    (hd : a ∣ x) (hphi : x.totient = a * c.totient) : (a + 1) ^ 2 ∣ x := by
  have ha : 0 < a := by have := hp.two_le; omega
  have hc : 0 < c := by by_contra! hh; simp [show c = 0 by omega] at he; omega
  have hdq : a + 1 ∣ x := by
    by_contra h
    have hnc : ¬ a + 1 ∣ c := fun hh => h (he ▸ dvd_mul_of_dvd_right hh b)
    have eq := U ((a + 1) * c) (by positivity) (by
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hnc, Nat.add_sub_cancel, hphi])
    rw [he] at eq
    exact hne (Nat.eq_of_mul_eq_mul_right hc eq).symm
  obtain ⟨m, hm⟩ := hdq
  have hm0 : 0 < m := by by_contra! hh; simp [show m = 0 by omega] at hm; omega
  by_contra h
  have hnm : ¬ a + 1 ∣ m := by
    intro hq
    apply h
    rw [hm, pow_two]
    exact Nat.mul_dvd_mul_left _ hq
  have hcop : Nat.Coprime a (a + 1) := by simp
  have ham : a ∣ m := hcop.dvd_of_dvd_mul_left (hm ▸ hd)
  have eq := U (a * m) (by positivity) (by
    rw [hm, phi_mul_dvd ha ham, Nat.totient_mul_of_prime_of_not_dvd hp hnm,
      Nat.add_sub_cancel])
  rw [hm] at eq
  exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self a) hm0)) eq

theorem square_predecessor {x a : ℕ} (hx : 0 < x)
    (U : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x)
    (hp : (a + 1).Prime) (h : a ^ 2 ∣ x) : (a + 1) ^ 2 ∣ x := by
  obtain ⟨v, hv⟩ := h
  have ha : 0 < a := by have := hp.two_le; omega
  have he : x = a * (a * v) := by rw [hv]; ring
  apply force_square hx U hp he (by omega) (he ▸ dvd_mul_right _ _)
  rw [he, phi_mul_dvd ha (dvd_mul_right _ _)]

theorem square_extra {x k : ℕ} (hx : 0 < x)
    (U : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x)
    (hk : 0 < k) (hbase : 36 * k ^ 2 ∣ x) (hhigh : 27 ∣ x → 108 * k ^ 2 ∣ x) :
    let b := if 27 ∣ x then 18 else 12
    (b * k + 1).Prime → (b * k + 1) ^ 2 ∣ x := by
  dsimp only
  split_ifs with h27
  · intro hp
    obtain ⟨v, hv⟩ := hhigh h27
    let m := 6 * k * v
    have he : x = (18 * k) * m := by dsimp [m]; rw [hv]; ring
    have h3 : 3 ∣ (6 * k) * m := ⟨2 * k * m, by ring⟩
    apply force_square hx U hp he (by omega) (he ▸ dvd_mul_right _ _)
    rw [show x = 3 * ((6 * k) * m) by rw [he]; ring,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3,
      phi_mul_dvd (by positivity) (show 6 * k ∣ m from dvd_mul_right _ _)]
    ring
  · intro hp
    obtain ⟨v, hv⟩ := hbase
    let m := 2 * k * v
    have he : x = (18 * k) * m := by dsimp [m]; rw [hv]; ring
    have hex : x = 9 * ((2 * k) * m) := by rw [hv]; ring
    have h3 : ¬ 3 ∣ (2 * k) * m := by
      rintro ⟨t, ht⟩
      exact h27 ⟨t, by rw [hex, ht]; ring⟩
    have hcop : Nat.Coprime 9 ((2 * k) * m) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2
    have hd : 12 * k ∣ x := ⟨3 * k * v, by rw [hv]; ring⟩
    apply force_square hx U hp he (by omega) hd
    rw [hex, Nat.totient_mul hcop,
      phi_mul_dvd (by positivity) (show 2 * k ∣ m from dvd_mul_right _ _)]
    rw [show Nat.totient 9 = 6 by decide]
    ring

theorem product_squares {x : ℕ} (t : Finset ℕ)
    (h : ∀ p ∈ t, p.Prime ∧ p ^ 2 ∣ x) : (∏ p ∈ t, p) ^ 2 ∣ x := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert q t hqt ih =>
    have hq := h q (Finset.mem_insert_self q t)
    have hrest (p : ℕ) (hp : p ∈ t) := h p (Finset.mem_insert_of_mem hp)
    have cop : Nat.Coprime q (∏ p ∈ t, p) :=
      Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes hq.1 (hrest p hp).1).mpr
        (fun e => hqt (e ▸ hp))
    rw [Finset.prod_insert hqt, mul_pow]
    exact (cop.pow 2 2).mul_dvd_of_dvd_of_dvd hq.2 (ih hrest)

theorem generate {x : ℕ} (hx : 0 < x) (h36 : 36 ∣ x)
    (U : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x)
    (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime ∧ 3 < p ∧ p ^ 2 ∣ x)
    (b : ℕ) (hb : b = 6 ∨ b = (if 27 ∣ x then 18 else 12)) :
    let q := b * (∏ p ∈ t, p) + 1
    q.Prime → q ^ 2 ∣ x := by
  let k := ∏ p ∈ t, p
  change (b * k + 1).Prime → (b * k + 1) ^ 2 ∣ x
  intro hp
  have hk : 0 < k := Finset.prod_pos fun p h => (ht p h).1.pos
  have hk2 : k ^ 2 ∣ x := product_squares t fun p h => ⟨(ht p h).1, (ht p h).2.2⟩
  have hc2 : Nat.Coprime 2 k := Nat.Coprime.prod_right fun p h =>
    (Nat.coprime_primes Nat.prime_two (ht p h).1).mpr (by have := (ht p h).2.1; omega)
  have hc3 : Nat.Coprime 3 k := Nat.Coprime.prod_right fun p h =>
    (Nat.coprime_primes Nat.prime_three (ht p h).1).mpr (by have := (ht p h).2.1; omega)
  have h36k : 36 * k ^ 2 ∣ x :=
    (((hc2.pow 2 2).mul_left (hc3.pow 2 2)) : Nat.Coprime 36 (k ^ 2)).mul_dvd_of_dvd_of_dvd h36 hk2
  rcases hb with rfl | rfl
  · apply square_predecessor hx U hp
    convert h36k using 1
    ring
  · apply square_extra hx U hk h36k _ hp
    intro h27
    have h4 := dvd_trans (by decide : 4 ∣ 36) h36
    have h108 := (show Nat.Coprime 4 27 by decide).mul_dvd_of_dvd_of_dvd h4 h27
    exact (((hc2.pow 2 2).mul_left (hc3.pow 3 2)) : Nat.Coprime 108 (k ^ 2)).mul_dvd_of_dvd_of_dvd h108 hk2

/-- A generated prime which is not squared gives an explicit totient partner. -/
def H1 : Prop := ∀ x q : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x → 25 ∣ x → 169 ∣ x →
    q ∈ ([31, 79] : List ℕ) → ¬ q ^ 2 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- Finite-generation alternative when 27 divides x. -/
def H2 : Prop := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 6 = 1) →
    7 ∈ S → 13 ∈ S → 19 ∈ S → 31 ∈ S → 43 ∈ S → 79 ∈ S →
    ∃ t ⊆ S, ∃ b ∈ ([6, 18] : List ℕ),
      let q := b * (∏ p ∈ t, p) + 1
      q.Prime ∧ q ∉ S

/-- Finite-generation alternative when 27 does not divide x. -/
def H3 : Prop := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 6 = 1) →
    7 ∈ S → 13 ∈ S → 31 ∈ S → 43 ∈ S → 79 ∈ S →
    ∃ t ⊆ S, ∃ b ∈ ([6, 12] : List ℕ),
      let q := b * (∏ p ∈ t, p) + 1
      q.Prime ∧ q ∉ S

lemma prime_mod_six_gt_three {p : ℕ} (hp : p.Prime) (hmod : p % 6 = 1) : 3 < p := by
  have := hp.two_le
  omega

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a014573_R1_H1_R2.H1 := by
  intro h1 h2 h3 x hx hd h8 h25 h169
  classical
  by_contra! bad
  have U (y : ℕ) (hy : 0 < y) (hφ : y.totient = x.totient) : y = x := by
    by_contra hne
    exact bad y hy hne hφ
  have hsquared : ∀ q ∈ ([31, 79] : List ℕ), q ^ 2 ∣ x := by
    intro q hq
    by_contra hsq
    obtain ⟨y, hy, hne, hφ⟩ := h1 x q hx hd h8 h25 h169 hq hsq
    exact hne (U y hy hφ)
  let S := x.primeFactors.filter fun p => p % 6 = 1 ∧ p ^ 2 ∣ x
  have mem {p : ℕ} : p ∈ S ↔ p.Prime ∧ p % 6 = 1 ∧ p ^ 2 ∣ x := by
    constructor
    · intro hp
      obtain ⟨hpf, hmod, hsq⟩ := Finset.mem_filter.mp hp
      exact ⟨(Nat.mem_primeFactors.mp hpf).1, hmod, hsq⟩
    · rintro ⟨hp, hmod, hsq⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, dvd_trans (by simp [pow_two]) hsq, hx.ne'⟩, hmod, hsq⟩
  have hS (p : ℕ) (hp : p ∈ S) := mem.mp hp
  have hbase (p : ℕ) (hp : p ∈ S) := And.intro (hS p hp).1 (hS p hp).2.1
  have h36 : 36 ∣ x := dvd_trans (by decide : 36 ∣ 1806 ^ 2) hd
  have seed {p : ℕ} (hp : p.Prime) (hmod : p % 6 = 1) (hsq : p ^ 2 ∣ x) : p ∈ S :=
    mem.mpr ⟨hp, hmod, hsq⟩
  have h7 : 7 ∈ S := seed (by decide) (by decide)
    (dvd_trans (by decide : 7 ^ 2 ∣ 1806 ^ 2) hd)
  have h13 : 13 ∈ S := seed (by decide) (by decide) (by simpa [pow_two] using h169)
  have h31 : 31 ∈ S := seed (by decide) (by decide) (hsquared 31 (by simp))
  have h43 : 43 ∈ S := seed (by decide) (by decide)
    (dvd_trans (by decide : 43 ^ 2 ∣ 1806 ^ 2) hd)
  have h79 : 79 ∈ S := seed (by decide) (by decide) (hsquared 79 (by simp))
  have closed (t : Finset ℕ) (ht : t ⊆ S) (b : ℕ)
      (hb : b = 6 ∨ b = (if 27 ∣ x then 18 else 12))
      (hp : (b * (∏ p ∈ t, p) + 1).Prime) :
      b * (∏ p ∈ t, p) + 1 ∈ S := by
    have hb6 : 6 ∣ b := by
      rcases hb with hb | hb
      · simp [hb]
      · rw [hb]
        split_ifs <;> decide
    obtain ⟨m, hm⟩ := hb6
    have hmod : (b * (∏ p ∈ t, p) + 1) % 6 = 1 := by
      simp [hm, Nat.mul_mod, Nat.add_mod, Nat.mul_assoc]
    refine mem.mpr ⟨hp, hmod, generate hx h36 U t ?_ b hb hp⟩
    intro p hp
    obtain ⟨hpr, hmodp, hsq⟩ := hS p (ht hp)
    exact ⟨hpr, prime_mod_six_gt_three hpr hmodp, hsq⟩
  by_cases h27 : 27 ∣ x
  · have h19 : 19 ∈ S := by
      simpa using closed ∅ (Finset.empty_subset S) 18 (by simp [h27]) (by decide)
    obtain ⟨t, ht, b, hb, hp, hnew⟩ := h2 S hbase h7 h13 h19 h31 h43 h79
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    apply hnew
    rcases hb with rfl | rfl
    · exact closed t ht 6 (Or.inl rfl) hp
    · exact closed t ht 18 (Or.inr (by simp [h27])) hp
  · obtain ⟨t, ht, b, hb, hp, hnew⟩ := h3 S hbase h7 h13 h31 h43 h79
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    apply hnew
    rcases hb with rfl | rfl
    · exact closed t ht 6 (Or.inl rfl) hp
    · exact closed t ht 12 (Or.inr (by simp [h27])) hp

end OMA.R_oeis_a014573_R1_H1_R2_H1_R1
