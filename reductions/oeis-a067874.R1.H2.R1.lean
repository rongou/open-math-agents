import OMAReductions.R_oeis_a067874_R1

/-!
For a repeated prime divisor q of P+1 put k=(P+1)/q², where P=p#.
The cofactor is 3 modulo 4 and is coprime to P. Moreover (qk)² is k
modulo P. This reduces the first possible cofactor to a finite sieve
independent of p. The last hypothesis only concerns the surviving region.
-/
namespace OMA.R_oeis_a067874_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 101 < p → p ≤ 227 → Squarefree (primorial p + 1)

def H2 : Prop :=
  ∀ k : ℕ, k % 4 = 3 → k.Coprime (primorial 101) →
    (∃ x : ℕ, x ^ 2 ≡ k [MOD primorial 101]) → 5273095699 ≤ k

def H3 : Prop :=
  ∀ p q k : ℕ, p.Prime → 227 < p → q.Prime → p < q →
    5273095699 ≤ k → k % 4 = 3 → p < k.minFac →
    (∃ x : ℕ, x ^ 2 ≡ k [MOD primorial p]) → q * q * k ≠ primorial p + 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a067874_R1.H2 := by
  intro small sieve rest p q hp hp101 hq hpq divides
  by_cases hp227 : p ≤ 227
  · exact (Nat.squarefree_iff_prime_squarefree.mp (small p hp hp101 hp227) q hq) divides
  obtain ⟨k, hk⟩ := divides
  have two_dvd : 2 ∣ primorial p := Nat.prime_two.dvd_primorial_iff.mpr (by omega)
  have not_four : ¬ 4 ∣ primorial p :=
    Nat.squarefree_iff_prime_squarefree.mp (squarefree_primorial p) 2 Nat.prime_two
  have primorial_mod : primorial p % 4 = 2 := by omega
  have qmod : q % 4 = 1 ∨ q % 4 = 3 := by
    have := hq.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at this
    omega
  have qsq : (q*q) % 4 = 1 := by
    rw [Nat.mul_mod]; rcases qmod with h | h <;> rw [h]
  have kmod : k % 4 = 3 := by
    have he := congrArg (· % 4) hk
    simpa [Nat.add_mod, Nat.mul_mod (q*q) k, primorial_mod, qsq] using he.symm
  have hkdiv : k ∣ primorial p + 1 := hk ▸ dvd_mul_left _ _
  have cop : k.Coprime (primorial p) :=
    (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)).coprime_dvd_left hkdiv
  have sq : (q*k)^2 ≡ k [MOD primorial p] := by
    calc
      (q*k)^2 = (primorial p + 1)*k := by rw [hk]; ring
      _ ≡ 1*k [MOD primorial p] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ primorial p + 1)).mpr (by simp) |>.symm.mul_right k
      _ = k := one_mul _
  have hsmall : primorial 101 ∣ primorial p := primorial_dvd_primorial (by omega)
  have kbound := sieve k kmod (cop.coprime_dvd_right hsmall) ⟨q*k, sq.of_dvd hsmall⟩
  have kmin : p < k.minFac := by
    apply OMA.R_oeis_a067874_R1.PrimorialPell.prime_gt_of_dvd_neighbor hp (Nat.minFac_prime (by omega))
    exact Or.inr ((Nat.minFac_dvd k).trans hkdiv)
  exact rest p q k hp (by omega) hq hpq kbound kmod kmin ⟨q*k, sq⟩ hk.symm

end OMA.R_oeis_a067874_R1_H2_R1
