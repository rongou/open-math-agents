import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H4.R1 of step BealConjecture.beal_conjecture.R1.H1.R2.H4
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Reduces the remaining odd-prime Beal signatures in R1.H1.R2.H4 by stripping any common prime
-- divisor to a primitive pairwise-coprime triple (a.Coprime b, a.Coprime c, b.Coprime c),
-- proving 2 <= c, 2 | a * b * c, exact 8-adic parity congruences (using u^k % 8 = u % 8 for odd u, k),
-- and the unconditional 3-adic congruence (a + b) % 3 = c % 3, then normalizing and splitting into
-- three canonical disjoint signature walls:
--   H1: equal-LHS signature (p, p, q) with 5 <= p, 5 <= q, p != q, and normalized a < b.
--   H2: mixed-equal signature (p, q, p) with 5 <= p, 5 <= q, p != q, and a < c.
--   H3: all-distinct odd-prime signature (x, y, z) with 3 <= x < y and z not in {x, y}.

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1

private theorem odd_sq_mod8 {u : ℕ} (hu : u % 2 = 1) : u ^ 2 % 8 = 1 := by
  have h8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem odd_pow_odd_mod8 {u k : ℕ} (hu : u % 2 = 1) (hk : k % 2 = 1) :
    u ^ k % 8 = u % 8 := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  have hsq : u ^ 2 % 8 = 1 := odd_sq_mod8 hu
  have h2m : ∀ n : ℕ, u ^ (2 * n) % 8 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : u ^ (2 * (n + 1)) = u ^ (2 * n) * u ^ 2 := by ring
      rw [hstep, Nat.mul_mod, ih, hsq]
  rw [hm, pow_succ, Nat.mul_mod, h2m m, one_mul, Nat.mod_mod]

private theorem pow_odd_mod3 (u : ℕ) {k : ℕ} (hk : k % 2 = 1) : u ^ k % 3 = u % 3 := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  have h3 : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases h3 with h0 | h1 | h2
  · rw [Nat.pow_mod, h0, hm, zero_pow (by omega)]; rfl
  · rw [Nat.pow_mod, h1, one_pow]; rfl
  · have h2sq : (2 ^ 2) % 3 = 1 := by decide
    have h2m : ∀ n : ℕ, 2 ^ (2 * n + 1) % 3 = 2 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        have hstep : 2 ^ (2 * (n + 1) + 1) = 2 ^ (2 * n + 1) * 2 ^ 2 := by ring
        rw [hstep, Nat.mul_mod, ih, h2sq]
    rw [Nat.pow_mod, h2, hm, h2m m]

private theorem even_pow_dvd8 {u k : ℕ} (hu : 2 ∣ u) (hk : 3 ≤ k) : 8 ∣ u ^ k := by
  have h1 : 2 ^ 3 ∣ 2 ^ k := pow_dvd_pow 2 hk
  have h2 : 2 ^ k ∣ u ^ k := pow_dvd_pow_of_dvd hu k
  exact dvd_trans (by decide : 8 ∣ 2 ^ 3) (dvd_trans h1 h2)

private theorem odd_of_coprime_even {u v : ℕ} (huv : u.Coprime v) (hv : 2 ∣ v) : u % 2 = 1 := by
  by_contra hue
  have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
  have h2g : 2 ∣ u.gcd v := Nat.dvd_gcd h2u hv
  rw [huv.gcd_eq_one] at h2g
  exact (by decide : ¬ 2 ∣ 1) h2g

private theorem coprime_triple_and_walls {a b c x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hx : 2 < x) (hxp : x.Prime) (hy : 2 < y) (hyp : y.Prime) (hz : 2 < z) (hzp : z.Prime)
    (heq : a ^ x + b ^ y = c ^ z) :
    2 ≤ c ∧ a.Coprime c ∧ b.Coprime c ∧ 2 ∣ a * b * c ∧ (a + b) % 3 = c % 3 ∧
      ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ x) ∨
       (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ y) ∨
       (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ z)) := by
  have hx_odd : x % 2 = 1 := hxp.eq_two_or_odd.resolve_left (by omega)
  have hy_odd : y % 2 = 1 := hyp.eq_two_or_odd.resolve_left (by omega)
  have hz_odd : z % 2 = 1 := hzp.eq_two_or_odd.resolve_left (by omega)
  have hc2 : 2 ≤ c := by
    by_contra hlt
    have ha1 : 1 ≤ a ^ x := pow_pos ha x
    have hb1 : 1 ≤ b ^ y := pow_pos hb y
    have h01 : c = 0 ∨ c = 1 := by omega
    rcases h01 with rfl | rfl
    · rw [zero_pow (by omega)] at heq; omega
    · rw [one_pow] at heq; omega
  have hac : a.Coprime c := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqa hqc
    have hqb_pow : q ∣ b ^ y := by
      have hsum : q ∣ a ^ x + b ^ y := by rw [heq]; exact dvd_pow hqc (by omega)
      exact (Nat.dvd_add_right (dvd_pow hqa (by omega))).mp hsum
    have hqb : q ∣ b := hq.dvd_of_dvd_pow hqb_pow
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hab.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hbc : b.Coprime c := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqb hqc
    have hqa_pow : q ∣ a ^ x := by
      have hsum : q ∣ a ^ x + b ^ y := by rw [heq]; exact dvd_pow hqc (by omega)
      exact (Nat.dvd_add_left (dvd_pow hqb (by omega))).mp hsum
    have hqa : q ∣ a := hq.dvd_of_dvd_pow hqa_pow
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hab.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hmod3 : (a + b) % 3 = c % 3 := by
    have h3 := congrArg (· % 3) heq
    rw [Nat.add_mod, pow_odd_mod3 a hx_odd, pow_odd_mod3 b hy_odd, pow_odd_mod3 c hz_odd] at h3
    omega
  have hwall :
      (2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ x) ∨
      (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ y) ∨
      (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ z) := by
    by_cases ha2 : a % 2 = 0
    · left
      have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha2
      have hbo : b % 2 = 1 := odd_of_coprime_even hab.symm h2a
      have hco : c % 2 = 1 := odd_of_coprime_even hac.symm h2a
      have h8a : 8 ∣ a ^ x := even_pow_dvd8 h2a (by omega)
      have h8 := congrArg (· % 8) heq
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h8a, odd_pow_odd_mod8 hbo hy_odd,
        odd_pow_odd_mod8 hco hz_odd] at h8
      exact ⟨h2a, hbo, hco, by omega, h8a⟩
    · have hao : a % 2 = 1 := by omega
      by_cases hb2 : b % 2 = 0
      · right; left
        have h2b : 2 ∣ b := Nat.dvd_of_mod_eq_zero hb2
        have hco : c % 2 = 1 := odd_of_coprime_even hbc.symm h2b
        have h8b : 8 ∣ b ^ y := even_pow_dvd8 h2b (by omega)
        have h8 := congrArg (· % 8) heq
        rw [Nat.add_mod, odd_pow_odd_mod8 hao hx_odd, Nat.mod_eq_zero_of_dvd h8b,
          odd_pow_odd_mod8 hco hz_odd] at h8
        exact ⟨h2b, hao, hco, by omega, h8b⟩
      · right; right
        have hbo : b % 2 = 1 := by omega
        have h2c : 2 ∣ c := by
          have ha_2 : a ^ x % 2 = 1 := by rw [Nat.pow_mod, hao, one_pow]; rfl
          have hb_2 : b ^ y % 2 = 1 := by rw [Nat.pow_mod, hbo, one_pow]; rfl
          have h2 := congrArg (· % 2) heq
          rw [Nat.add_mod, ha_2, hb_2] at h2
          by_contra hc_not
          have hco : c % 2 = 1 := by
            have : c % 2 ≠ 0 := fun h => hc_not (Nat.dvd_of_mod_eq_zero h)
            omega
          have hc_2 : c ^ z % 2 = 1 := by rw [Nat.pow_mod, hco, one_pow]; rfl
          omega
        have h8c : 8 ∣ c ^ z := even_pow_dvd8 h2c (by omega)
        have h8 := congrArg (· % 8) heq
        rw [Nat.add_mod, odd_pow_odd_mod8 hao hx_odd, odd_pow_odd_mod8 hbo hy_odd,
          Nat.mod_eq_zero_of_dvd h8c] at h8
        exact ⟨h2c, hao, hbo, by omega, h8c⟩
  have h2abc : 2 ∣ a * b * c := by
    rcases hwall with ⟨h2a, _⟩ | ⟨h2b, _⟩ | ⟨h2c, _⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2a b) c
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2b a) c
    · exact dvd_mul_of_dvd_right h2c (a * b)
  exact ⟨hc2, hac, hbc, h2abc, hmod3, hwall⟩

def H1 : Prop :=
  ∀ {a b c p q : ℕ}, 0 < a → a < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → 5 ≤ p → 5 ≤ q → p ≠ q →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ p) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ p) ∨
     (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ q)) →
    a ^ p + b ^ p ≠ c ^ q

def H2 : Prop :=
  ∀ {a b c p q : ℕ}, 0 < a → 0 < b → 2 ≤ c → a < c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → 5 ≤ p → 5 ≤ q → p ≠ q →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ p) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ q) ∨
     (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ p)) →
    a ^ p + b ^ q ≠ c ^ p

def H3 : Prop :=
  ∀ {a b c x y z : ℕ}, 0 < a → 0 < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    2 < x → x.Prime → x < y → y.Prime → 2 < z → z.Prime → z ≠ x → z ≠ y →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ x) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ y) ∨
     (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ z)) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R1_H1_R2.H4 := by
  intro h1 h2 h3 A B C x y z hA hB _hC ⟨hx2, hxp⟩ ⟨hy2, hyp⟩ ⟨hz2, hzp⟩ hnotxy hnotxz hnotyz heq
  by_cases hcop : A.Coprime B
  · exfalso
    have hApos : 0 < A := Nat.pos_of_ne_zero hA
    have hBpos : 0 < B := Nat.pos_of_ne_zero hB
    have hprim : ∀ {a b x' y' : ℕ}, 0 < a → 0 < b → a.Coprime b →
        2 < x' → x'.Prime → 2 < y' → y'.Prime → x' ≤ y' →
        ¬ (x' = y' ∧ (z = x' ∨ z = 3 ∨ x' = 3)) →
        ¬ (x' = z ∧ (y' = 3 ∨ x' = 3)) →
        ¬ (y' = z ∧ (x' = 3 ∨ y' = 3)) →
        a ^ x' + b ^ y' = C ^ z → False := by
      intro a b x' y' hap hbp hab hx' hx'p hy' hy'p hxy_le hnx'y' hnx'z hny'z heq'
      obtain ⟨hc2, hac, hbc, h2abc, hmod3, hwall⟩ :=
        coprime_triple_and_walls hap hbp hab hx' hx'p hy' hy'p hz2 hzp heq'
      by_cases hxy_eq : x' = y'
      · subst hxy_eq
        have hz_ne : x' ≠ z := fun h => hnx'y' ⟨rfl, Or.inl h.symm⟩
        have hz_ne3 : z ≠ 3 := fun h => hnx'y' ⟨rfl, Or.inr (Or.inl h)⟩
        have hx_ne3 : x' ≠ 3 := fun h => hnx'y' ⟨rfl, Or.inr (Or.inr h)⟩
        have hx5 : 5 ≤ x' := by
          have : x' % 2 = 1 := hx'p.eq_two_or_odd.resolve_left (by omega)
          omega
        have hz5 : 5 ≤ z := by
          have : z % 2 = 1 := hzp.eq_two_or_odd.resolve_left (by omega)
          omega
        rcases lt_trichotomy a b with hlt | heq_ab | hgt
        · exact h1 hap hlt hc2 hab hac hbc hx'p hzp hx5 hz5 hz_ne h2abc hmod3 hwall heq'
        · subst heq_ab
          have ha1 : a = 1 := by simpa using hab
          rw [ha1, one_pow] at heq'
          have h2 : C ^ z = 2 := by omega
          have h8 : 8 ≤ C ^ z := by
            calc 8 = 2 ^ 3 := by decide
              _ ≤ 2 ^ z := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              _ ≤ C ^ z := Nat.pow_le_pow_left hc2 z
          omega
        · have hwall_sw :
              (2 ∣ b ∧ a % 2 = 1 ∧ C % 2 = 1 ∧ a % 8 = C % 8 ∧ 8 ∣ b ^ x') ∨
              (2 ∣ a ∧ b % 2 = 1 ∧ C % 2 = 1 ∧ b % 8 = C % 8 ∧ 8 ∣ a ^ x') ∨
              (2 ∣ C ∧ b % 2 = 1 ∧ a % 2 = 1 ∧ (b + a) % 8 = 0 ∧ 8 ∣ C ^ z) := by
            rcases hwall with h | h | ⟨h1', h2', h3', h4', h5'⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨h1', h3', h2', by omega, h5'⟩)
          exact h1 hbp hgt hc2 hab.symm hbc hac hx'p hzp hx5 hz5 hz_ne
            (by rwa [mul_comm b a]) (by omega) hwall_sw (by rw [add_comm]; exact heq')
      · by_cases hxz_eq : x' = z
        · subst hxz_eq
          have hy_ne3 : y' ≠ 3 := fun h => hnx'z ⟨rfl, Or.inl h⟩
          have hx_ne3 : x' ≠ 3 := fun h => hnx'z ⟨rfl, Or.inr h⟩
          have hx5 : 5 ≤ x' := by
            have : x' % 2 = 1 := hx'p.eq_two_or_odd.resolve_left (by omega)
            omega
          have hy5 : 5 ≤ y' := by
            have : y' % 2 = 1 := hy'p.eq_two_or_odd.resolve_left (by omega)
            omega
          have haltc : a < C := by
            have hlt : a ^ x' < C ^ x' := by
              have : 0 < b ^ y' := pow_pos hbp y'
              omega
            exact (Nat.pow_lt_pow_iff_left (by omega : x' ≠ 0)).mp hlt
          exact h2 hap hbp hc2 haltc hab hac hbc hx'p hy'p hx5 hy5 hxy_eq h2abc hmod3 hwall heq'
        · by_cases hyz_eq : y' = z
          · subst hyz_eq
            have hx_ne3 : x' ≠ 3 := fun h => hny'z ⟨rfl, Or.inl h⟩
            have hy_ne3 : y' ≠ 3 := fun h => hny'z ⟨rfl, Or.inr h⟩
            have hx5 : 5 ≤ x' := by
              have : x' % 2 = 1 := hx'p.eq_two_or_odd.resolve_left (by omega)
              omega
            have hy5 : 5 ≤ y' := by
              have : y' % 2 = 1 := hy'p.eq_two_or_odd.resolve_left (by omega)
              omega
            have hbltc : b < C := by
              have hlt : b ^ y' < C ^ y' := by
                have : 0 < a ^ x' := pow_pos hap x'
                omega
              exact (Nat.pow_lt_pow_iff_left (by omega : y' ≠ 0)).mp hlt
            have hwall_sw :
                (2 ∣ b ∧ a % 2 = 1 ∧ C % 2 = 1 ∧ a % 8 = C % 8 ∧ 8 ∣ b ^ y') ∨
                (2 ∣ a ∧ b % 2 = 1 ∧ C % 2 = 1 ∧ b % 8 = C % 8 ∧ 8 ∣ a ^ x') ∨
                (2 ∣ C ∧ b % 2 = 1 ∧ a % 2 = 1 ∧ (b + a) % 8 = 0 ∧ 8 ∣ C ^ y') := by
              rcases hwall with h | h | ⟨h1', h2', h3', h4', h5'⟩
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr ⟨h1', h3', h2', by omega, h5'⟩)
            exact h2 hbp hap hc2 hbltc hab.symm hbc hac hy'p hx'p hy5 hx5 (Ne.symm hxy_eq)
              (by rwa [mul_comm b a]) (by omega) hwall_sw (by rw [add_comm]; exact heq')
          · have hlt_xy : x' < y' := by omega
            exact h3 hap hbp hc2 hab hac hbc hx' hx'p hlt_xy hy'p hz2 hzp
              (Ne.symm hxz_eq) (Ne.symm hyz_eq) h2abc hmod3 hwall heq'
    rcases le_total x y with hxy | hyx
    · exact hprim hApos hBpos hcop hx2 hxp hy2 hyp hxy hnotxy hnotxz hnotyz heq
    · exact hprim hBpos hApos hcop.symm hy2 hyp hx2 hxp hyx
        (fun ⟨he, hd⟩ => hnotxy ⟨he.symm, by subst he; exact hd⟩)
        hnotyz hnotxz (by rw [add_comm]; exact heq)
  · obtain ⟨p, hp, hpA, hpB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hpCz : p ∣ C ^ z := by
      rw [← heq]
      exact dvd_add (dvd_pow hpA (by omega)) (dvd_pow hpB (by omega))
    exact ⟨p, hp, hpA, hpB, hp.dvd_of_dvd_pow hpCz⟩

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1
