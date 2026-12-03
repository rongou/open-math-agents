import OMAStatements.S_oeis_a298904
import Mathlib

/-!
# A298904 reduces to terminal peaks of increasing chains

An upward step from a prime a has value 2a - 1, and an upward step whose
value exceeds five ends at a prime congruent to one modulo twelve. Such
ascents extend along the second-kind Cunningham chain 1 + 2^k (a - 1).
Fermat's little theorem makes the chain composite by index a - 1, so each
reachable vertex lies below either the initial bound max(p, 5) or a
reachable terminal peak congruent to one modulo twelve.

The first remaining condition controls peaks whose composite successor
has one prime factor. Its exponent must be a nontrivial power of two:
a larger odd part would give a proper factor of the prime peak by the
factorization of an odd power plus one. The second condition controls
peaks whose successor has at least two distinct prime factors.

Source: https://oeis.org/A298904
-/

namespace OMA.R_oeis_a298904_R1

open OMA.S_oeis_a298904

private theorem ascending_step {a b : ℕ} (ha : a.Prime) (hab : Step a b) (hlt : a < b) :
    b = 2 * a - 1 := by
  obtain ⟨k, hk⟩ := hab.2
  have hb := hab.1.two_le
  have ha₂ := ha.two_le
  have hk1 : k = 1 := by
    by_contra hne
    have hk2 : 2 ≤ k := by
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk
        omega
      omega
    have hle := Nat.mul_le_mul (show a ≤ b by omega) hk2
    omega
  simpa [hk1] using hk.symm

private theorem ascending_mod_twelve {a b : ℕ} (ha : a.Prime) (hab : Step a b)
    (hab' : a < b) (hb : 5 < b) : b % 12 = 1 := by
  have hval := ascending_step ha hab hab'
  have hodd : a % 2 = 1 := by
    rcases ha.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have ha3 : a % 3 = 1 := by
    have ha0 : a % 3 ≠ 0 := by
      intro h
      have hae := (Nat.dvd_prime_two_le ha (by decide : 2 ≤ 3)).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have ha2 : a % 3 ≠ 2 := by
      intro h
      have hdiv : 3 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
      have hbe := (Nat.dvd_prime_two_le hab.1 (by decide : 2 ≤ 3)).mp hdiv
      omega
    omega
  omega

private theorem reachable_prime {a b : ℕ} (ha : a.Prime) (hb : b ∈ Reach a) : b.Prime := by
  induction hb with
  | refl => exact ha
  | tail _ h _ => exact h.1

private theorem reach_cover {p q : ℕ} (hp : p.Prime) (hq : q ∈ Reach p) :
    q ≤ max p 5 ∨ ∃ r ∈ Reach p, q ≤ r ∧ r % 12 = 1 := by
  induction hq with
  | refl => exact Or.inl (le_max_left _ _)
  | @tail a b hpa hab ih =>
      by_cases hsmall : b ≤ a
      · exact ih.imp (hsmall.trans) (by
          rintro ⟨r, hr, har, hr12⟩
          exact ⟨r, hr, hsmall.trans har, hr12⟩)
      · by_cases hb : b ≤ 5
        · exact Or.inl (hb.trans (le_max_right _ _))
        · exact Or.inr ⟨b, hpa.tail hab, le_rfl,
            ascending_mod_twelve (reachable_prime hp hpa) hab (by omega) (by omega)⟩

theorem reaches_terminal {q : ℕ} (hq : q.Prime) (hmod : q % 12 = 1) :
    ∃ r ∈ Reach q, q ≤ r ∧ r % 12 = 1 ∧ ¬ (2 * r - 1).Prime := by
  classical
  have hq₂ := hq.two_le
  have hq_gt : 2 < q := by omega
  let F := fun k : ℕ => 2 ^ k * (q - 1) + 1
  have hfzero : F 0 = q := by simp [F]; omega
  have hfsucc (k : ℕ) : F (k + 1) = 2 * F k - 1 := by
    calc
      F (k + 1) = 2 * (2 ^ k * (q - 1)) + 1 := by dsimp [F]; rw [pow_succ]; ring
      _ = 2 * F k - 1 := by dsimp [F]; omega
  have hfge (k : ℕ) : q ≤ F k := by
    have hpow : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow k 2 (by decide)
    dsimp [F]
    have h := Nat.mul_le_mul_right (q - 1) hpow
    omega
  have hfmod (k : ℕ) : F k % 12 = 1 := by
    have hqmod : q - 1 ≡ 0 [MOD 12] := by
      change (q - 1) % 12 = 0
      omega
    have h := (hqmod.mul_left (2 ^ k)).add_right 1
    simpa [F, Nat.ModEq] using h
  have hcop : (2 : ℕ).Coprime q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd =>
      (by omega : 2 ≠ q) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd))
  have hfermat : (2 : ℕ) ^ (q - 1) ≡ 1 [MOD q] := by
    simpa only [Nat.totient_prime hq] using Nat.ModEq.pow_totient hcop
  have hdiv : q ∣ F (q - 1) := by
    apply Nat.dvd_of_mod_eq_zero
    have h := (hfermat.mul_right (q - 1)).add_right 1
    simpa [F, Nat.ModEq, Nat.sub_add_cancel (show 1 ≤ q by omega)] using h
  have hnprime : ¬ (F (q - 1)).Prime := by
    intro hf
    have hp := (Nat.prime_dvd_prime_iff_eq hq hf).mp hdiv
    have hpw : 2 ≤ (2 : ℕ) ^ (q - 1) := by
      obtain ⟨k, hk⟩ : ∃ k, q - 1 = k + 1 := ⟨q - 2, by omega⟩
      rw [hk, pow_succ]
      have := Nat.one_le_pow k 2 (by decide)
      omega
    have hl := Nat.mul_le_mul_right (q - 1) hpw
    dsimp [F] at hp
    omega
  have hex : ∃ k, ¬ (F (k + 1)).Prime := by
    refine ⟨q - 2, ?_⟩
    rwa [show q - 2 + 1 = q - 1 by omega]
  let t := Nat.find hex
  have hchain (k : ℕ) (hk : k ≤ t) : F k ∈ Reach q := by
    induction k with
    | zero => rw [hfzero]; exact Relation.ReflTransGen.refl
    | succ k ih =>
        have hprime : (F (k + 1)).Prime := by
          by_contra h
          exact Nat.find_min hex (show k < t by omega) h
        refine (ih (by omega)).tail ⟨hprime, ?_⟩
        rw [← hfsucc]
  refine ⟨F t, hchain t le_rfl, hfge t, hfmod t, ?_⟩
  rw [← hfsucc]
  exact Nat.find_spec hex

/-- A prime-power successor of a terminal prime has exponent a positive power of two. -/
theorem terminal_prime_power {q : ℕ} (hq : q.Prime) (hn : ¬ (2 * q - 1).Prime)
    (hc : (2 * q - 1).primeFactors.card ≤ 1) :
    ∃ r e : ℕ, r.Prime ∧ 0 < e ∧ 2 * q - 1 = r ^ (2 ^ e) := by
  have hq₂ := hq.two_le
  have hc₁ : (2 * q - 1).primeFactors.card = 1 := by
    by_contra h
    have hc₀ : (2 * q - 1).primeFactors.card = 0 := by omega
    rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at hc₀
    omega
  have hpow := isPrimePow_iff_card_primeFactors_eq_one.mpr hc₁
  obtain ⟨r, k, hr, hk, heq⟩ := (isPrimePow_nat_iff _).mp hpow
  have hro : Odd r := by
    rcases hr.eq_two_or_odd with rfl | h
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ] at heq
      omega
    · exact Nat.odd_iff.mpr h
  obtain ⟨e, d, hd, he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hk)
  let z := r ^ (2 ^ e)
  have hz : 1 < z := one_lt_pow₀ hr.one_lt (by positivity)
  have hzodd := Nat.odd_iff.mp (hro.pow (n := 2 ^ e))
  change z % 2 = 1 at hzodd
  have hzpow : z ^ d = 2 * q - 1 := by simpa only [z, ← pow_mul, ← he] using heq
  have hd₁ : d = 1 := by
    by_contra hne
    have hdp := Nat.odd_iff.mp hd
    have hdl : 1 < d := by omega
    have hlt : z < z ^ d := by simpa using pow_lt_pow_right₀ hz hdl
    have hdvd : z + 1 ∣ 2 * q := by
      simpa only [one_pow, hzpow, show 2 * q - 1 + 1 = 2 * q by omega] using
        hd.nat_add_dvd_pow_add_pow z 1
    have hhalf : 2 * ((z + 1) / 2) = z + 1 := by omega
    rw [← hhalf, mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)] at hdvd
    have hcontra :=
      (Nat.dvd_prime_two_le hq (show 2 ≤ (z + 1) / 2 by omega)).mp hdvd
    omega
  have hepos : 0 < e := by
    by_contra! hep
    have hk₁ : k = 1 := by simp [he, show e = 0 by omega, hd₁]
    rw [hk₁, pow_one] at heq
    exact hn (heq ▸ hr)
  exact ⟨r, e, hr, hepos, by simpa [hd₁, z] using hzpow.symm⟩

/-- Control terminal peaks whose successors are prime powers with a positive power-of-two exponent. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ B : ℕ, ∀ q ∈ Reach p, q % 12 = 1 →
    (∃ r e : ℕ, r.Prime ∧ 0 < e ∧ 2 * q - 1 = r ^ (2 ^ e)) → q ≤ B

/-- Control the terminal peaks whose successors contain at least two distinct prime factors. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ B : ℕ, ∀ q ∈ Reach p, q % 12 = 1 →
    ¬ (2 * q - 1).Prime → 1 < (2 * q - 1).primeFactors.card → q ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a298904.main := by
  intro h₁ h₂ p hp
  obtain ⟨B₁, hB₁⟩ := h₁ p hp
  obtain ⟨B₂, hB₂⟩ := h₂ p hp
  apply (Set.finite_Iic (max (max p 5) (max B₁ B₂))).subset
  intro q hq
  change q ≤ max (max p 5) (max B₁ B₂)
  rcases reach_cover hp hq with hsmall | ⟨r, hr, hqr, hmod⟩
  · exact hsmall.trans (le_max_left _ _)
  · obtain ⟨t, ht, hrt, htmod, htn⟩ := reaches_terminal (reachable_prime hp hr) hmod
    have hreach : t ∈ Reach p := Relation.ReflTransGen.trans hr ht
    suffices t ≤ max B₁ B₂ by omega
    rcases le_or_gt (2 * t - 1).primeFactors.card 1 with hcard | hcard
    · exact (hB₁ t hreach htmod (terminal_prime_power (reachable_prime hp hreach) htn hcard)).trans (le_max_left _ _)
    · exact (hB₂ t hreach htmod htn hcard).trans (le_max_right _ _)

theorem bounded_peaks_iff : (H1 ∧ H2) ↔ type_of% @OMA.S_oeis_a298904.main := by
  refine ⟨fun h => main h.1 h.2, fun h => ⟨?_, ?_⟩⟩
  · intro p hp
    obtain ⟨B,hB⟩ := (h p hp).bddAbove
    exact ⟨B, fun q hq _ _ => hB hq⟩
  · intro p hp
    obtain ⟨B,hB⟩ := (h p hp).bddAbove
    exact ⟨B, fun q hq _ _ _ => hB hq⟩

end OMA.R_oeis_a298904_R1
