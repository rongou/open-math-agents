import OMAStatements.S_oeis_a015126
import Mathlib.Tactic.NormNum.Prime

/-! The prime support determines an inverse totient by Euler's product identity.
Using the witnesses of @sturdy4days (desk note 142972), we certify the exact least preimage. -/
-- uses note #142972

abbrev t : ℕ := 25387551686656
abbrev oddWitness : ℕ := 51878909956305
abbrev evenWitness : ℕ := 50973714157568
def possible : Finset ℕ := {2, 3, 5, 17, 47, 257, 11777, 65537, 188417, 12348030977}
def divisorsToTry : Finset ℕ :=
  {2, 3, 5, 7, 11, 17, 19, 31, 37, 67, 97, 149, 499, 641, 647, 1031, 1123, 552841}
def oddParts : Finset ℕ := {1, 23, 257, 5911}

lemma block (p a n : ℕ) (hp : p.Prime) (ha : 0 < a) (hc : (p^a).Coprime n) :
    (p^a * n).totient = p^(a-1) * (p-1) * n.totient := by
  rw [Nat.totient_mul hc, Nat.totient_prime_pow hp ha]

lemma odd_totient : oddWitness.totient = t := by
  rw [show oddWitness = 3^1*(5^1*(17^1*(47^1*(257^2*(65537^1*1))))) by rfl]
  repeat rw [block _ _ _ (by norm_num) (by decide) (by decide)]
  decide

lemma even_totient : evenWitness.totient = t := by
  rw [show evenWitness = 2^12*(257^2*(188417^1*1)) by rfl]
  repeat rw [block _ _ _ (by norm_num) (by decide) (by decide)]
  decide

lemma odd_parts {d : ℕ} (hd : d ∣ 5911) : d ∈ oddParts := by
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (show d ∣ 23*257 from hd)
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 23)).1 hx with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 257)).1 hy with rfl | rfl <;> decide

set_option maxRecDepth 10000 in
lemma sieve : ∀ i : Fin 33, ∀ b ∈ oddParts,
    let p := 2^i.val*b+1
    p ∈ possible ∨ ∃ q ∈ divisorsToTry, 1 < q ∧ q < p ∧ q ∣ p := by
  decide +kernel

lemma support {n : ℕ} (ht : n.totient = t) : n.primeFactors ⊆ possible := by
  intro p h
  have hp := Nat.prime_of_mem_primeFactors h
  have hd := Nat.dvd_of_mem_primeFactors h
  have hpred := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime hp, ht] at hpred
  obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul (show p-1 ∣ 2^32*5911 from hpred)
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ha
  have hs := sieve ⟨i, by omega⟩ b (odd_parts hb)
  dsimp only at hs
  have he : 2^i*b+1 = p := by have := hp.one_lt; omega
  rw [he] at hs
  rcases hs with h | ⟨q, hq, h1, hlt, hdiv⟩
  · exact h
  · rcases hp.eq_one_or_self_of_dvd _ hdiv with h | h <;> omega

def prodP (s : Finset ℕ) := ∏ p ∈ s, p
def prodPred (s : Finset ℕ) := ∏ p ∈ s, (p-1)
def candidate (s : Finset ℕ) := t * prodP s / prodPred s

set_option maxRecDepth 20000 in
lemma test_supports : ∀ s ∈ possible.powerset,
    let m := candidate s
    t * prodP s = m * prodPred s →
    (2 ∣ m → 2 ∈ s) → (23 ∣ m → 23 ∈ s) → (257 ∣ m → 257 ∈ s) → evenWitness ≤ m := by
  decide +kernel

lemma lower_bound {n : ℕ} (ht : n.totient = t) : evenWitness ≤ n := by
  have hn : n ≠ 0 := by rintro rfl; norm_num [t] at ht
  let s := n.primeFactors
  have hprod : t * prodP s = n * prodPred s := ht ▸ Nat.totient_mul_prod_primeFactors n
  have hpos : 0 < prodPred s :=
    Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hc : candidate s = n := by rw [candidate, hprod, Nat.mul_div_cancel _ hpos]
  have h := test_supports s (Finset.mem_powerset.mpr (support ht))
  dsimp only at h
  rw [hc] at h
  exact h hprod (fun hd => Nat.prime_two.mem_primeFactors hd hn)
    (fun hd => (by norm_num : Nat.Prime 23).mem_primeFactors hd hn)
    (fun hd => (by norm_num : Nat.Prime 257).mem_primeFactors hd hn)

open OMA.S_oeis_a015126 in
lemma least_preimage : aSeq 51878909956305 = 50973714157568 := by
  apply Nat.le_antisymm
  · exact Nat.find_min' _ (even_totient.trans odd_totient.symm)
  · have he : (aSeq oddWitness).totient = oddWitness.totient :=
      Nat.find_spec (⟨oddWitness, rfl⟩ : ∃ k : ℕ, k.totient = oddWitness.totient)
    exact lower_bound (he.trans odd_totient)


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a015126.main) := by
  intro h
  have ho := h 51878909956305 (by decide)
  rw [least_preimage] at ho
  exact (by decide : ¬ Odd 50973714157568) ho
