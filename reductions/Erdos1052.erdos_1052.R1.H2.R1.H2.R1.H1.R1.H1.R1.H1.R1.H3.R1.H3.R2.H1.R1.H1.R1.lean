import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H1_R1
import Mathlib

-- Source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H1.R1.lean
/-! The ratio bound constrains every repeated prime. In the gain estimate, charge
the three known large primes separately before bounding the remaining factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H1_R1_H1_R1

open scoped BigOperators

private def M : ℕ := 7455602825647884208337395736200454918783366342657
private def Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
private def forced : Finset ℕ := {2424833, M, Q}

private def gain (z : ℕ) : ℚ := 1 + 5 / (z : ℚ)

private def PrimeWindow (S : Finset ℕ) (T : ℕ) : Prop :=
  (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) ∧
  ∃ z ∈ S, z ≤ T

private def BoundedOn (C : Finset ℕ → Prop) (T : ℕ) : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
  ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
  ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
  4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
    ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
    (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
    ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
  16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
  31 ∣ n →
  (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
  223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
  2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
  padicValNat 2 n % 1024 = 512 →
  2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
  (∀ p∈forced, p∈S ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization p) +
      1 + (padicValNat 2 n).factorization p = n.factorization p) →
  M^64∣n → 64∣n.factorization M → Q^4∣n → 4∣n.factorization Q →
  n.factorization Q % 16 ≠ 8 → n.factorization Q % 64 ≠ 32 →
  n.factorization Q % 256 ≠ 128 → 4 ≤ S.card →
  n.factorization Q % 8 = 4 → 6 ≤ S.card →
  (1117553^4∣n ∧ 4∣n.factorization 1117553 ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 1117553) = n.factorization 1117553) →
  (2091409^16∣n ∧ 16∣n.factorization 2091409 ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 2091409) = n.factorization 2091409) →
n.factorization Q % 16 = 4 → Q ^ n.factorization Q % 17 = 13 →
  C S → PrimeWindow S T → padicValNat 2 n ≤ A

private lemma minBound (S : Finset ℕ)
    (hsize : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z := by
  have hcast : ∀ z ∈ S, (S.card : ℚ) + 3 ≤ (z : ℚ) := by
    intro z hz
    exact_mod_cast (hsize z hz).2
  have hden : ∀ z ∈ S, 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    intro z hz
    linarith [hcast z hz]
  have hfactor : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    apply (le_div_iff₀ (hden z hz)).2
    have hc : 0 ≤ (S.card : ℚ) := by positivity
    linarith
  intro z hz
  let f : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 2 - (S.card : ℚ))
  have herase : 1 ≤ ∏ x ∈ S.erase z, f x :=
    Finset.one_le_prod fun x hx => hfactor x (Finset.mem_erase.mp hx).2
  have hfz : 0 ≤ f z := zero_le_one.trans (hfactor z hz)
  have hsingle : f z ≤ ∏ x ∈ S, f x := by
    calc
      f z = f z * 1 := (mul_one _).symm
      _ ≤ f z * ∏ x ∈ S.erase z, f x := mul_le_mul_of_nonneg_left herase hfz
      _ = ∏ x ∈ S, f x := Finset.mul_prod_erase S f hz
  have hle := hsingle.trans hprod
  have hcross := (div_le_iff₀ (hden z hz)).1 hle
  have hnat : (2101 : ℚ) * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by
    linarith
  exact_mod_cast hnat

private lemma gainLe {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    gain y ≤ gain x := by
  have hxq : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx
  have hxyq : (x : ℚ) ≤ (y : ℚ) := by exact_mod_cast hxy
  unfold gain
  have hdiv : (5 : ℚ) / (y : ℚ) ≤ 5 / (x : ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) hxq hxyq
  linarith

private lemma gainGeOne (z : ℕ) : 1 ≤ gain z := by
  unfold gain
  have h : (0 : ℚ) ≤ 5 / (z : ℚ) := by positivity
  linarith

private lemma gainProdLe (S : Finset ℕ) (z : ℕ)
    (h : ∀ x ∈ S, gain x ≤ gain z) :
    ∏ x ∈ S, gain x ≤ gain z ^ S.card := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun x _ => zero_le_one.trans (gainGeOne x)) h

private lemma gainWindow (S : Finset ℕ) (T k : ℕ)
    (hT : 0 < T)
    (hsub : forced ⊆ S)
    (hc : S.card ≤ k + 3)
    (hcheck : gain T ^ k * gain 2400000 ^ 3 ≤ 5001 / 5000)
    (hgain : 5001 / 5000 < ∏ z ∈ S, gain z) :
    ∃ z ∈ S, z ≤ T := by
  classical
  by_contra! hmiss
  have hcard : forced.card = 3 := by
    norm_num [forced, M, Q, Finset.card_insert_of_notMem, Finset.mem_insert]
  have hrest : (S \ forced).card ≤ k := by
    rw [Finset.card_sdiff_of_subset hsub, hcard]
    omega
  have hrestprod : ∏ z ∈ S \ forced, gain z ≤ gain T ^ k := by
    refine (gainProdLe (S \ forced) T ?_).trans (pow_le_pow_right₀ (gainGeOne T) hrest)
    intro z hz
    exact gainLe hT (Nat.le_of_lt (hmiss z (Finset.mem_sdiff.mp hz).1))
  have hforcedprod : ∏ z ∈ forced, gain z ≤ gain 2400000 ^ 3 := by
    rw [← hcard]
    apply gainProdLe
    intro z hz
    apply gainLe (by decide)
    simp only [forced, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h <;> subst z <;> norm_num [M, Q]
  have hpos : 0 ≤ ∏ z ∈ forced, gain z := by
    apply Finset.prod_nonneg
    intro z hz
    unfold gain
    positivity
  have htotal : ∏ z ∈ S, gain z ≤ gain T ^ k * gain 2400000 ^ 3 := by
    rw [← Finset.prod_sdiff hsub]
    exact mul_le_mul hrestprod hforcedprod hpos (by unfold gain; positivity)
  exact (not_lt_of_ge (htotal.trans hcheck)) hgain

def H1 : Prop := BoundedOn (fun S => S.card ≤ 22) 495000

def H2 : Prop := BoundedOn (fun S => 23 ≤ S.card) 1060000

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨A₂, hA₂⟩ := h2
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hsq S hS hlarge hprod hd4 h3 h5 h7 h19 hN hd16 hne64 h31 hsmall h223 h607 h48 hgain hlo hhi h2626 hex h1024 h2424 hne8
  intro m q hledger hM64 hvM hQ4 hvQ hne16 hne64q hne256 hsc4 he8 hsc6 h1117 h2091 hres hpow
  have hsub : forced ⊆ S := fun z hz => (hledger z hz).1
  have hmin := minBound S hlarge hprod
  by_cases hc : S.card ≤ 22
  · have hw := gainWindow S 495000 19 (by decide) hsub hc (by norm_num [gain]) hgain
    have hle := hA₁ n hn hsq S hS hlarge hprod hd4 h3 h5 h7 h19 hN hd16 hne64 h31 hsmall h223 h607 h48 hgain hlo hhi h2626 hex h1024 h2424 hne8 hledger hM64 hvM hQ4 hvQ hne16 hne64q hne256 hsc4 he8 hsc6 h1117 h2091 hres hpow hc ⟨hmin, hw⟩
    exact hle.trans (Nat.le_max_left _ _)
  · have hw := gainWindow S 1060000 41 (by decide) hsub hhi (by norm_num [gain]) hgain
    have hle := hA₂ n hn hsq S hS hlarge hprod hd4 h3 h5 h7 h19 hN hd16 hne64 h31 hsmall h223 h607 h48 hgain hlo hhi h2626 hex h1024 h2424 hne8 hledger hM64 hvM hQ4 hvQ hne16 hne64q hne256 hsc4 he8 hsc6 h1117 h2091 hres hpow (show 22 < S.card from lt_of_not_ge hc) ⟨hmin, hw⟩
    exact hle.trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H1_R1_H1_R1
