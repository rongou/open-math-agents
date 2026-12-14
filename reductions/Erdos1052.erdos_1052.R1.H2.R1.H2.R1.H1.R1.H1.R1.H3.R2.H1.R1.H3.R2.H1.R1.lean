import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R2
import Mathlib

-- Source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H3.R2.lean
-- The ratio cap bounds the cardinality in terms of every repeated prime.
-- Removing the known large factor from the gain leaves at most 19 factors,
-- or at most 9 when there are ten repeated primes.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R2_H1_R1

open scoped BigOperators

private def Q : ℕ := 59649589127497217

private def gain (z : ℕ) : ℚ := 1 + 5 / (z : ℚ)

private def leastCutoff (S : Finset ℕ) : ℕ := if S.card ≤ 10 then 112600 else 237600

private def bounded (C : ℕ → Finset ℕ → Prop) : Prop :=
∀ r : ℕ, r < 250100 → 1899 ≤ r → r % 256 = 1 →
    256 ∣ orderOf (2 : ZMod r) → ¬ 512 ∣ orderOf (2 : ZMod r) →
    r % 512 = 1 →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 128 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
      59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
      n.factorization 59649589127497217 % 128 ≠ 64 →
      n.factorization 59649589127497217 % 256 ≠ 128 →
      (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) → C r S → padicValNat 2 n ≤ A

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

private lemma gainWindow (S : Finset ℕ) (T k : ℕ) (hT : 0 < T)
    (hQ : Q ∈ S) (hc : S.card ≤ k + 1)
    (hcheck : gain T ^ k * gain Q ≤ 2501 / 2500)
    (hgain : 2501 / 2500 < ∏ z ∈ S, gain z) :
    ∃ z ∈ S, z ≤ T := by
  by_contra! hmiss
  have hrest : (S.erase Q).card ≤ k := by
    have hcard := Finset.card_erase_add_one hQ
    omega
  have hsmall : ∏ z ∈ S.erase Q, gain z ≤ gain T ^ k := by
    refine (gainProdLe (S.erase Q) T ?_).trans (pow_le_pow_right₀ (gainGeOne T) hrest)
    intro z hz
    exact gainLe hT (Nat.le_of_lt (hmiss z (Finset.mem_erase.mp hz).2))
  have htotal : ∏ z ∈ S, gain z ≤ gain T ^ k * gain Q := by
    rw [← Finset.prod_erase_mul S gain hQ]
    exact mul_le_mul_of_nonneg_right hsmall (zero_le_one.trans (gainGeOne Q))
  exact (not_lt_of_ge (htotal.trans hcheck)) hgain

private lemma cutoffWitness (S : Finset ℕ) (hQ : Q ∈ S) (hc : S.card ≤ 20)
    (hgain : 2501 / 2500 < ∏ z ∈ S, gain z) :
    ∃ z ∈ S, z ≤ leastCutoff S := by
  unfold leastCutoff
  split_ifs with hs
  · exact gainWindow S 112600 9 (by decide) hQ (by omega) (by norm_num [gain, Q]) hgain
  · exact gainWindow S 237600 19 (by decide) hQ (by omega) (by norm_num [gain, Q]) hgain

def H1 : Prop := bounded (fun r S => (∀ z ∈ S, r ≤ z) ∧ r ≤ leastCutoff S)

def H2 : Prop := bounded (fun r S => ∃ z ∈ S, z < r ∧ z ≤ leastCutoff S)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R2.H1 := by
  intro h1 h2 r hr hi hm hord hnot h512
  obtain ⟨A₁, hA₁⟩ := h1 r hr hi hm hord hnot h512
  obtain ⟨A₂, hA₂⟩ := h2 r hr hi hm hord hnot h512
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hsq S hS hlarge hprod hd4 h3 h5 h7 h19 hN hd16 hne64 h31 hsmall
    h223 h991 h1783 h128 hgain hcard hrS hrd hres hQ hQ16 hQ128 hQ256
  have hbound := minBound S hlarge hprod
  obtain ⟨w, hw, hcut⟩ := cutoffWitness S hQ hcard hgain
  by_cases hleast : ∀ z ∈ S, r ≤ z
  · have hbranch : (∀ z ∈ S, r ≤ z) ∧ r ≤ leastCutoff S :=
      ⟨hleast, (hleast w hw).trans hcut⟩
    have hle := hA₁ n hn hsq S hS hlarge hprod hd4 h3 h5 h7 h19 hN hd16 hne64 h31 hsmall
      h223 h991 h1783 h128 hgain hcard hrS hrd hres hQ hQ16 hQ128 hQ256 hbound hbranch
    exact hle.trans (Nat.le_max_left _ _)
  · have hbranch : ∃ z ∈ S, z < r ∧ z ≤ leastCutoff S := by
      by_cases hrCut : r ≤ leastCutoff S
      · push_neg at hleast
        obtain ⟨z, hz, hzr⟩ := hleast
        exact ⟨z, hz, hzr, hzr.le.trans hrCut⟩
      · exact ⟨w, hw, lt_of_le_of_lt hcut (lt_of_not_ge hrCut), hcut⟩
    have hle := hA₂ n hn hsq S hS hlarge hprod hd4 h3 h5 h7 h19 hN hd16 hne64 h31 hsmall
      h223 h991 h1783 h128 hgain hcard hrS hrd hres hQ hQ16 hQ128 hQ256 hbound hbranch
    exact hle.trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R2_H1_R1
