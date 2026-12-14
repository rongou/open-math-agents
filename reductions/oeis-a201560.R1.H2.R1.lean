import OMAReductions.R_oeis_a201560_R1
import Mathlib

/-!
The local conditions are the classical Giuga and Carmichael restrictions
(e.g. Borwein et al., https://www.cecm.sfu.ca/~pborwein/PAPERS/P114.pdf).
The reduction adds a modulus-square restriction on the reciprocal index
whenever the prime factors are all one modulo a common modulus.
-/

-- Credit: @damred
namespace OMA.R_oeis_a201560_R1_H2_R1

open OMA.S_oeis_a201560
open scoped BigOperators

private theorem sum_range_pow_zmod {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (∑ j ∈ Finset.range p, (j : ZMod p)^k) = if p-1 ∣ k then -1 else 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let phi : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => x, Units.val_injective⟩
  have hmap : Finset.univ.map phi = (Finset.univ : Finset (ZMod p)) \ {0} := by
    ext x
    simpa only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and, Finset.mem_sdiff, Finset.mem_singleton, phi] using
      (show (∃ u : (ZMod p)ˣ, (u : ZMod p) = x) ↔ x ≠ 0 from isUnit_iff_ne_zero)
  have hrange : (∑ j ∈ Finset.range p, (j : ZMod p)^k) = ∑ x : ZMod p, x^k := by
    refine Finset.sum_bij (s := Finset.range p) (t := (Finset.univ : Finset (ZMod p)))
      (f := fun j => (j : ZMod p)^k) (g := fun j => j^k) (fun j _ => (j : ZMod p)) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_univ _
    · intro j hj j' hj' heq
      have hh := (ZMod.natCast_eq_natCast_iff' j j' p).mp heq
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hj), Nat.mod_eq_of_lt (Finset.mem_range.mp hj')] at hh
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intro j hj
      rfl
  rw [hrange, ← Finset.sum_sdiff ({0} : Finset (ZMod p)).subset_univ,
    Finset.sum_singleton, zero_pow hk, add_zero, ← hmap, Finset.sum_map]
  simpa only [phi, Function.Embedding.coeFn_mk, Units.val_pow_eq_pow_val, ZMod.card] using
    FiniteField.sum_pow_units (ZMod p) k

private theorem sum_blocks {p k : ℕ} (m : ℕ) :
    (∑ j ∈ Finset.range (m*p), (j : ZMod p)^k) =
      (m : ZMod p) * ∑ j ∈ Finset.range p, (j : ZMod p)^k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]

/-- At each prime divisor, the power sum forces both local conditions. -/
theorem local_conditions {n p : ℕ} (hn : 1 < n) (ha : a n = 0)
    (hp : p.Prime) (hd : p ∣ n) : p-1 ∣ n-1 ∧ n/p ≡ 1 [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hzero : (∑ j ∈ Finset.Ico 1 n, (j : ZMod p)^(n-1)) + 1 = 0 := by
    have hdn : n ∣ (∑ j ∈ Finset.Ico 1 n, j^(n-1)) + 1 :=
      Nat.dvd_of_mod_eq_zero ha
    have hdp := hd.trans hdn
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff _ _).mpr hdp
  have hI : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hfull : (∑ j ∈ Finset.range n, (j : ZMod p)^(n-1)) + 1 = 0 := by
    rw [hI, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega : n-1 ≠ 0), zero_add]
    exact hzero
  conv at hfull => lhs; lhs; arg 1; rw [← Nat.div_mul_cancel hd]
  rw [sum_blocks, sum_range_pow_zmod hp (by omega)] at hfull
  split_ifs at hfull with h
  · have heq : ((n/p : ℕ) : ZMod p) = (1 : ℕ) := by
      push_cast
      linear_combination -hfull
    exact ⟨h, (ZMod.natCast_eq_natCast_iff _ _ _).mp heq⟩
  · simp at hfull

private theorem prime_mem_odd {n : ℕ} (hn : 1 < n) (hs : Squarefree n) (ha : a n = 0)
    (hnp : ¬ n.Prime) : 2 ∉ n.primeFactors := by
  intro h2
  have hdn : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2
  have hex : ∃ p ∈ n.primeFactors, p ≠ 2 := by
    by_contra! h
    have heq : n.primeFactors = {2} := by
      ext p
      simp only [Finset.mem_singleton]
      exact ⟨h p, fun hp => hp ▸ h2⟩
    exact hnp (by
      have hf := Nat.prod_primeFactors_of_squarefree hs
      rw [heq, Finset.prod_singleton] at hf
      rw [← hf]
      decide)
  obtain ⟨p, hp, hp2⟩ := hex
  have hpP := Nat.prime_of_mem_primeFactors hp
  have hodd := hpP.odd_of_ne_two hp2
  have hp2d : 2 ∣ p-1 := by
    have := Nat.odd_iff.mp hodd
    omega
  have hb := (local_conditions hn ha hpP (Nat.dvd_of_mem_primeFactors hp)).1
  have hd := hp2d.trans hb
  omega

private theorem index_exists {n : ℕ} (hn : 1 < n) (hs : Squarefree n) (ha : a n = 0)
    (hnp : ¬ n.Prime) : ∃ k : ℕ, 0 < k ∧ (∑ p ∈ n.primeFactors, n / p) = k*n+1 := by
  classical
  let S := n.primeFactors
  let T := ∑ p ∈ S, n/p
  have hS : S.Nonempty := Nat.nonempty_primeFactors.mpr hn
  obtain ⟨p, hp⟩ := hS
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp_lt : p < n := by
    have := Nat.le_of_mem_primeFactors hp
    by_contra! h
    have hen : p = n := by omega
    exact hnp (hen ▸ hpp)
  have hn_div : 1 < n/p := by
    by_contra! h
    have hc := Nat.div_mul_cancel hpd
    interval_cases hval : n/p <;> simp at hc <;> omega
  have hT : 1 < T := by
    exact hn_div.trans_le (Finset.single_le_sum (f := fun q => n/q) (fun _ _ => Nat.zero_le _) hp)
  have hdp (q : ℕ) (hq : q ∈ S) : q ∣ T-1 := by
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqn := Nat.dvd_of_mem_primeFactors hq
    have hloc := (local_conditions hn ha hqp hqn).2
    have hzero (r : ℕ) (hr : r ∈ S.erase q) : q ∣ n/r := by
      obtain ⟨hne, hrS⟩ := Finset.mem_erase.mp hr
      have hrp := Nat.prime_of_mem_primeFactors hrS
      have hrn := Nat.dvd_of_mem_primeFactors hrS
      have hqr : (q*r) ∣ n :=
        ((Nat.coprime_primes hqp hrp).mpr hne.symm).mul_dvd_of_dvd_of_dvd hqn hrn
      obtain ⟨z, hz⟩ := hqr
      have hnew : n/r = q*z := by
        apply Nat.eq_of_mul_eq_mul_right hrp.pos
        calc
          n/r*r = n := Nat.div_mul_cancel hrn
          _ = (q*r)*z := hz
          _ = q*z*r := by ring
      rw [hnew]
      exact dvd_mul_right _ _
    have hsum : q ∣ ∑ r ∈ S.erase q, n/r := Finset.dvd_sum hzero
    have hTmod : T ≡ 1 [MOD q] := by
      have hm := Nat.modEq_zero_iff_dvd.mpr hsum
      change (∑ r ∈ S, n/r) ≡ 1 [MOD q]
      rw [← Finset.add_sum_erase _ _ hq]
      simpa only [add_zero] using hloc.add hm
    exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ T)).mp hTmod.symm
  have hdiv : n ∣ T-1 := by
    have hsub : S ⊆ (T-1).primeFactors := by
      intro q hq
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hdp q hq, by omega⟩
    have hx := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hsub
    have hprod : (∏ i ∈ S, i) = n := Nat.prod_primeFactors_of_squarefree hs
    rw [← hprod]
    exact hx.trans (Nat.prod_primeFactors_dvd (T-1))
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨k, ?_, ?_⟩
  · by_contra! h
    have hz : k = 0 := by omega
    rw [hz, mul_zero] at hk
    omega
  · change T = k*n+1
    rw [Nat.mul_comm k n]
    omega

private theorem prod_square_zero {R : Type*} [CommRing R] {z : R}
    (hz : z*z = 0) (s : Finset ℕ) (b : ℕ → R) :
    (∏ p ∈ s, (1+z*b p)) = 1+z*(∑ p ∈ s, b p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih]
    calc
      _ = 1+z*(b x + ∑ p ∈ s, b p) + (z*z)*(b x*(∑ p ∈ s, b p)) := by ring
      _ = _ := by rw [hz, zero_mul, add_zero]

/-- If every prime factor is one modulo m, the reciprocal index plus one
determines the number of prime factors modulo m squared. -/
theorem index_modulus_square {n k m : ℕ} (hs : Squarefree n)
    (hk : (∑ p ∈ n.primeFactors, n/p) = k*n+1)
    (hm : ∀ p ∈ n.primeFactors, p % m = 1) :
    k+1 ≡ n.primeFactors.card [MOD (m*m)] := by
  classical
  let R := ZMod (m*m)
  let z : R := m
  let s := n.primeFactors
  let b (p : ℕ) : R := (p/m : ℕ)
  let B : R := ∑ p ∈ s, b p
  let N : R := n
  let C : R := s.card
  have hz : z*z = 0 := by
    change (m : ZMod (m*m)) * m = 0
    rw [← Nat.cast_mul, ZMod.natCast_self]
  have hfact {p : ℕ} (hp : p ∈ s) : (p : R) = 1+z*b p := by
    have h := Nat.mod_add_div p m
    rw [hm p hp] at h
    change ((p : ℕ) : ZMod (m*m)) = 1 + (m : ZMod (m*m)) * ((p/m : ℕ) : ZMod (m*m))
    nth_rw 1 [← h]
    push_cast
    rfl
  have hprod : (∏ p ∈ s, p) = n := Nat.prod_primeFactors_of_squarefree hs
  have hprodR {t : Finset ℕ} (ht : t ⊆ s) :
      (∏ p ∈ t, (p : R)) = 1+z*(∑ p ∈ t, b p) := by
    rw [← prod_square_zero hz t b]
    exact Finset.prod_congr rfl fun p hp => hfact (ht hp)
  have hcast_prod (t : Finset ℕ) :
      ((∏ p ∈ t, p : ℕ) : R) = ∏ p ∈ t, (p : R) :=
    map_prod (Nat.castRingHom R) (fun p : ℕ => p) t
  have hN : N = 1+z*B := by
    unfold N B
    rw [← hprod, hcast_prod]
    exact hprodR (Finset.Subset.rfl)
  have hver {p : ℕ} (hp : p ∈ s) :
      (n/p : ℕ) = ∏ q ∈ s.erase p, q := by
    have hpP := Nat.prime_of_mem_primeFactors hp
    apply Nat.eq_of_mul_eq_mul_left hpP.pos
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]
    exact hprod.symm.trans (Finset.mul_prod_erase s (fun p : ℕ => p) hp).symm
  have hterm (p : ℕ) (hp : p ∈ s) : ((n/p : ℕ) : R)+z*b p = N := by
    rw [hver hp, hcast_prod]
    rw [hprodR (Finset.erase_subset _ _), hN]
    have hB : B = b p + ∑ q ∈ s.erase p, b q := by
      exact (Finset.add_sum_erase s b hp).symm
    rw [hB]
    ring
  have hsum : (∑ p ∈ s, ((n/p : ℕ) : R)) + z*B = C*N := by
    calc
      _ = ∑ p ∈ s, (((n/p : ℕ) : R)+z*b p) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ _p ∈ s, N := Finset.sum_congr rfl hterm
      _ = _ := by simp [C, nsmul_eq_mul]
  have hkR : (∑ p ∈ s, ((n/p : ℕ) : R)) = (k : R)*N+1 := by
    calc
      _ = (Nat.castRingHom R) (∑ p ∈ s, n/p) := (map_sum (Nat.castRingHom R) (fun p => n/p) s).symm
      _ = _ := by
        change (Nat.castRingHom R) (∑ p ∈ n.primeFactors, n/p) = _
        rw [hk, map_add, map_mul, map_one]
        rfl
  have heq : ((k : R)+1)*N = C*N := by
    calc
      _ = ((k : R)*N+1)+z*B := by rw [hN]; ring
      _ = C*N := by rw [← hkR, hsum]
  have hInv : N*(1-z*B) = 1 := by
    calc
      _ = 1-(z*z)*(B*B) := by rw [hN]; ring
      _ = _ := by rw [hz, zero_mul, sub_zero]
  have he := congrArg (fun x : R => x*(1-z*B)) heq
  have hcast : ((k : R)+1) = C := by
    simpa only [mul_assoc, hInv, mul_one] using he
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_add, Nat.cast_one, C, s] using hcast

private theorem index_small {n k : ℕ} (hk0 : 0 < k)
    (hk : (∑ p ∈ n.primeFactors, n/p) = k*n+1) :
    k+1 < n.primeFactors.card := by
  have hb : (∑ p ∈ n.primeFactors, 2*(n/p)) ≤ ∑ _p ∈ n.primeFactors, n := by
    apply Finset.sum_le_sum
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    calc
      _ ≤ p*(n/p) := Nat.mul_le_mul_right _ hpP.two_le
      _ = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  rw [← Finset.mul_sum, hk, Finset.sum_const, nsmul_eq_mul] at hb
  have hc : 2*k < n.primeFactors.card := by
    by_contra! h
    have h' := Nat.mul_le_mul_right n h
    rw [Nat.mul_add, ← mul_assoc] at hb
    change (2*k)*n+2 ≤ n.primeFactors.card*n at hb
    omega
  omega

private theorem common_modulus_strict {n k m : ℕ} (hs : Squarefree n)
    (hk0 : 0 < k) (hk : (∑ p ∈ n.primeFactors, n/p) = k*n+1)
    (hm : ∀ p ∈ n.primeFactors, p % m = 1) :
    m*m+(k+1) ≤ n.primeFactors.card := by
  have hmod := index_modulus_square hs hk hm
  have hklt := index_small hk0 hk
  have hd : m*m ∣ n.primeFactors.card-(k+1) :=
    (Nat.modEq_iff_dvd' hklt.le).mp hmod
  have hh := Nat.le_of_dvd (by omega : 0 < n.primeFactors.card-(k+1)) hd
  omega

/-- An unbounded obstruction: a common residue one modulo m requires at
least m^2+2 distinct prime factors. -/
theorem common_modulus_le_card {n m : ℕ} (hn : 1 < n) (hs : Squarefree n)
    (ha : a n = 0) (hnp : ¬ n.Prime)
    (hm : ∀ p ∈ n.primeFactors, p % m = 1) :
    m*m+2 ≤ n.primeFactors.card := by
  obtain ⟨k, hk0, hk⟩ := index_exists hn hs ha hnp
  have := common_modulus_strict hs hk0 hk hm
  omega

/-- Candidates with reciprocal index one. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n → a n = 0 →
    2 ∉ n.primeFactors →
    (∀ p ∈ n.primeFactors, p-1 ∣ n-1 ∧ n/p ≡ 1 [MOD p]) →
    (∑ p ∈ n.primeFactors, n/p) = n+1 →
    (∀ m : ℕ, (∀ p ∈ n.primeFactors, p % m = 1) →
      2 ≡ n.primeFactors.card [MOD (m*m)] ∧ m*m+2 ≤ n.primeFactors.card) → n.Prime

/-- Candidates with reciprocal index at least two. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n → a n = 0 →
    2 ∉ n.primeFactors →
    (∀ p ∈ n.primeFactors, p-1 ∣ n-1 ∧ n/p ≡ 1 [MOD p]) →
    ∀ k : ℕ, 2 ≤ k → (∑ p ∈ n.primeFactors, n/p) = k*n+1 →
    (∀ m : ℕ, (∀ p ∈ n.primeFactors, p % m = 1) →
      k+1 ≡ n.primeFactors.card [MOD (m*m)] ∧ m*m+(k+1) ≤ n.primeFactors.card) → n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a201560_R1.H2 := by
  intro small large n hn hs ha
  by_contra hnp
  have h2 := prime_mem_odd hn hs ha hnp
  have hloc : ∀ p ∈ n.primeFactors, p-1 ∣ n-1 ∧ n/p ≡ 1 [MOD p] :=
    fun p hp => local_conditions hn ha (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk0, hk⟩ := index_exists hn hs ha hnp
  have hbound (m : ℕ) (hm : ∀ p ∈ n.primeFactors, p % m = 1) :
      k+1 ≡ n.primeFactors.card [MOD (m*m)] ∧ m*m+(k+1) ≤ n.primeFactors.card :=
    ⟨index_modulus_square hs hk hm, common_modulus_strict hs hk0 hk hm⟩
  by_cases hk1 : k = 1
  · subst k
    exact hnp (small n hn hs ha h2 hloc (by simpa only [one_mul] using hk) hbound)
  · exact hnp (large n hn hs ha h2 hloc k (by omega) hk hbound)

end OMA.R_oeis_a201560_R1_H2_R1
