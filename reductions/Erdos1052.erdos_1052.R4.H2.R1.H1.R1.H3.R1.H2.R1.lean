import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H2_R1

open Finset

-- Edges of an injective partial map without loops form paths and cycles.
-- A matching takes at least one edge out of every three.
def H1 : Prop :=
  ∀ (T : Finset ℕ) (w : ℕ → ℕ), Set.InjOn w (↑T) →
    (∀ p ∈ T, w p ≠ p) →
    ∃ U ⊆ T, Disjoint U (U.image w) ∧ T.card ≤ 3 * U.card

-- Bound independent pairs of prime factors linked by the least odd factor rule.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ (U : Finset ℕ) (w : ℕ → ℕ), U ⊆ n.primeFactors →
    Disjoint U (U.image w) →
    (∀ p ∈ U, p % 4 = 1 ∧ w p ∈ n.primeFactors ∧
      11 ≤ w p ∧ n.factorization (w p) % 4 = 2 ∧
      (w p % 5 = 1 ∨ w p % 5 = 4) ∧ ((w p ^ 2 + 1) / 2).minFac = p) →
    U.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1.H2 := by
  classical
  rintro hmatch ⟨K, hK⟩
  refine ⟨3 * K, fun n hn => ?_⟩
  let T := n.primeFactors.filter fun p => p % 4 = 1 ∧
    ∃ q ∈ n.primeFactors, 11 ≤ q ∧ n.factorization q % 4 = 2 ∧
      (q % 5 = 1 ∨ q % 5 = 4) ∧ ((q ^ 2 + 1) / 2).minFac = p
  have witnesses (p : ℕ) (hp : p ∈ T) := (mem_filter.mp hp).2.2
  let w := fun p => if hp : p ∈ T then (witnesses p hp).choose else 0
  have hw (p : ℕ) (hp : p ∈ T) : w p ∈ n.primeFactors ∧
      11 ≤ w p ∧ n.factorization (w p) % 4 = 2 ∧
      (w p % 5 = 1 ∨ w p % 5 = 4) ∧ ((w p ^ 2 + 1) / 2).minFac = p := by
    simpa only [w, dif_pos hp] using (witnesses p hp).choose_spec
  have inj : Set.InjOn w (↑T) := by
    intro p hp r hr he
    simpa only [he, (hw r hr).2.2.2.2] using (hw p hp).2.2.2.2.symm
  have loops (p : ℕ) (hp : p ∈ T) : w p ≠ p := by
    intro he
    obtain ⟨_, hl, _, _, hf⟩ := hw p hp
    rw [he] at hl hf
    have hd := Nat.minFac_dvd ((p ^ 2 + 1) / 2)
    rw [hf] at hd
    have hprime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hodd := hprime.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := hodd
    have hhalf : (p ^ 2 + 1) / 2 * 2 = p ^ 2 + 1 := by
      have hh : p ^ 2 + 1 = 2 * (2*k^2 + 2*k + 1) := by rw [hk]; ring
      omega
    have hfull : p ∣ p ^ 2 + 1 := hhalf ▸ dvd_mul_of_dvd_left hd 2
    have hone : p ∣ 1 := (Nat.dvd_add_right (dvd_pow_self p (by decide : 2 ≠ 0))).mp hfull
    have := Nat.le_of_dvd Nat.zero_lt_one hone
    omega
  obtain ⟨U, hU, hdis, hcard⟩ := hmatch T w inj loops
  exact hcard.trans (Nat.mul_le_mul_left 3 (hK n hn U w
    (fun p hp => (mem_filter.mp (hU hp)).1) hdis
    (fun p hp => ⟨(mem_filter.mp (hU hp)).2.1, hw p (hU hp)⟩)))

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H2_R1
