import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1
import Mathlib.NumberTheory.PrimesCongruentOne

/-! Cyclotomic size and shared prime factors at even indices. -/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1_H1_R1

open Polynomial

-- The cyclotomic value exceeds the largest prime factor of its index.
def H1 : Prop :=
  ∀ x k : ℕ, 2 ≤ x → 2 ≤ k → (x ≠ 2 ∨ k ≠ 3) →
    (2 * k).primeFactors.sup id < ((cyclotomic (2 * k) ℤ).eval (x : ℤ)).natAbs

-- If all prime factors are shared with the index, only its largest prime
-- can occur, and it occurs at most once.
def H2 : Prop :=
  ∀ x n : ℕ, 2 ≤ x → 3 ≤ n →
    (∀ p : ℕ, p.Prime → p ∣ ((cyclotomic n ℤ).eval (x : ℤ)).natAbs → p ∣ n) →
    ((cyclotomic n ℤ).eval (x : ℤ)).natAbs ∣ n.primeFactors.sup id

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1.H1 := by
  intro size shared x k hx hk he
  let n := 2 * k
  have hn : 3 ≤ n := by dsimp [n]; omega
  have hlarge := size x k hx hk he
  change n.primeFactors.sup id < ((cyclotomic n ℤ).eval (x : ℤ)).natAbs at hlarge
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 k, by omega⟩
  have hpos : 2 ≤ n.primeFactors.sup id := Finset.le_sup (f := id) htwo
  have hex : ∃ p : ℕ, p.Prime ∧ p ∣ ((cyclotomic n ℤ).eval (x : ℤ)).natAbs ∧ ¬p ∣ n := by
    by_contra! hall
    exact hlarge.not_ge (Nat.le_of_dvd (by omega) (shared x n hx hn hall))
  obtain ⟨p, hp, hdiv, hpn⟩ := hex
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (n : ZMod p) := NeZero.of_not_dvd (ZMod p) hpn
  have hroot : IsRoot (cyclotomic n (ZMod p)) (x : ZMod p) := by
    rw [IsRoot.def, ← map_cyclotomic_int n (ZMod p), eval_map]
    rw [← map_natCast (Int.castRingHom (ZMod p)) x]
    rw [eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.1
    exact_mod_cast hdiv
  have hprim := isRoot_cyclotomic_iff.mp hroot
  have horder := hprim.eq_orderOf
  have hx0 := hprim.ne_zero (by omega : n ≠ 0)
  refine ⟨p, hp, ?_, horder.symm, ?_⟩
  · have hsq : ((x : ZMod p) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2]
      exact hprim.pow_eq_one
    have hne : (x : ZMod p) ^ k ≠ 1 := by
      intro h
      have hd := orderOf_dvd_of_pow_eq_one h
      rw [← horder] at hd
      have := Nat.le_of_dvd (by omega : 0 < k) hd
      dsimp [n] at this
      omega
    have hneg := (sq_eq_one_iff.mp hsq).resolve_left hne
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [hneg]
  · rw [show 2 * k = orderOf (x : ZMod p) from horder]
    exact ZMod.orderOf_dvd_card_sub_one hx0

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1_H1_R1
