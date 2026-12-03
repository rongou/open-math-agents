import FormalConjectures.ErdosProblems.«931»
import Mathlib.Order.Interval.Finset.Nat

-- Reduction Erdos931.erdos_931.variants.additional_condition.R2
-- Credit: @perturbedmuffin

/-!
# Boundary strips for Erdős Problem 931

For each pair of lengths, it suffices to bound the smaller of the distances to
`n₂ = n₁ + k₁` and `n₂ = 2(n₁ + k₁)`. The two strips have very different
prime-incidence patterns. In the first, every common prime divides a positive
bounded difference between block entries. In the second, a common prime above
an explicit bound must pair a later entry with exactly twice the earlier one.
The first and last earlier entries cannot both have such a partner, and one
of the first two later entries is odd. This produces two positive integers
with bounded prime factors and bounded nonzero difference in either strip.

`H1` is the fixed finite prime set and bounded nonzero difference case of the
classical S-unit theorem. `H2` asks for bounded strip width. The elementary
matching argument connects them to the exact ordered finiteness target. The
separation method is also discussed in Venkat, *Equal prime divisors in disjoint
blocks of consecutive integers*, Section 6.1.
-/

namespace OMA.R_Erdos931_erdos_931_variants_additional_condition_R2

open BigOperators Finset

private theorem positive_block (n k : ℕ) : 0 < ∏ i ∈ Icc 1 k, (n + i) :=
  prod_pos fun i hi => by have := (mem_Icc.mp hi).1; omega

private theorem match_prime {x y k l p i : ℕ} (hp : p.Prime) (hi : i ∈ Icc 1 k)
    (hd : p ∣ x + i)
    (heq : (∏ a ∈ Icc 1 k, (x + a)).primeFactors = (∏ b ∈ Icc 1 l, (y + b)).primeFactors) :
    ∃ j ∈ Icc 1 l, p ∣ y + j := by
  have hmem : p ∈ (∏ a ∈ Icc 1 k, (x + a)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd.trans (dvd_prod_of_mem (x + ·) hi), (positive_block x k).ne'⟩
  rw [heq] at hmem
  exact (hp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hmem)

private theorem nearby_dvd_eq {p u v B : ℕ} (hu : p ∣ u) (hv : p ∣ v)
    (huv : u ≤ v + B) (hvu : v ≤ u + B) (hp : B < p) : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · have hh := Nat.le_of_dvd (show 0 < v - u by omega) (Nat.dvd_sub hv hu)
    omega
  · exact h
  · have hh := Nat.le_of_dvd (show 0 < u - v by omega) (Nat.dvd_sub hu hv)
    omega

private theorem lower_strip_pair {x y k l D : ℕ} (hk : 2 ≤ k) (hsep : x + k ≤ y)
    (hgap : y - (x + k) ≤ D)
    (heq : (∏ i ∈ Icc 1 k, (x + i)).primeFactors = (∏ j ∈ Icc 1 l, (y + j)).primeFactors) :
    ∀ p : ℕ, p.Prime → p ∣ (x + 1) * (x + 2) → p ≤ D + k + l := by
  have hsmall (i : ℕ) (hi : i ∈ Icc 1 k) {p : ℕ} (hp : p.Prime) (hd : p ∣ x + i) :
      p ≤ D + k + l := by
    obtain ⟨j, hj, hdj⟩ := match_prime hp hi hd heq
    have hi' := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    have hle := Nat.le_of_dvd (show 0 < y + j - (x + i) by omega) (Nat.dvd_sub hdj hd)
    omega
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact hsmall 1 (by simp [show 1 ≤ k by omega]) hp h
  · exact hsmall 2 (mem_Icc.mpr ⟨by decide, hk⟩) hp h

private theorem upper_strip_pair {x y k l D : ℕ} (hl : 2 ≤ l) (hk : l ≤ k)
    (hy : y ≤ 2 * (x + k)) (hgap : 2 * (x + k) - y ≤ D)
    (heq : (∏ i ∈ Icc 1 k, (x + i)).primeFactors = (∏ j ∈ Icc 1 l, (y + j)).primeFactors) :
    ∃ u v : ℕ, x ≤ u ∧ 0 < u ∧ 0 < v ∧ u ≠ v ∧
      u ≤ v + (D + 2 * k + l) ∧ v ≤ u + (D + 2 * k + l) ∧
      (∀ p : ℕ, p.Prime → p ∣ u * v → p ≤ D + 2 * k + l) := by
  let B := D + 2 * k + l
  have hnear {i j : ℕ} (hi : i ∈ Icc 1 k) (hj : j ∈ Icc 1 l) :
      2 * (x + i) ≤ y + j + B ∧ y + j ≤ 2 * (x + i) + B := by
    have hi' := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    dsimp [B]
    omega
  have hleft : ∃ i ∈ Icc 1 k, ∀ j ∈ Icc 1 l, 2 * (x + i) ≠ y + j := by
    by_cases h : ∃ j ∈ Icc 1 l, 2 * (x + 1) = y + j
    · obtain ⟨j₁, hj₁, he₁⟩ := h
      refine ⟨k, mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      intro j₂ hj₂ he₂
      have h₁ := mem_Icc.mp hj₁
      have h₂ := mem_Icc.mp hj₂
      omega
    · exact ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, fun j hj hjEq => h ⟨j, hj, hjEq⟩⟩
  obtain ⟨i, hi, hiNo⟩ := hleft
  have hirange := mem_Icc.mp hi
  have hright : ∃ j ∈ Icc 1 l, (y + j) % 2 = 1 := by
    by_cases h : y % 2 = 0
    · exact ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩
    · exact ⟨2, mem_Icc.mpr ⟨by decide, hl⟩, by omega⟩
  obtain ⟨j, hj, hjOdd⟩ := hright
  have hjrange := mem_Icc.mp hj
  refine ⟨2 * (x + i), y + j, by omega, by omega, by omega, by omega,
    (hnear hi hj).1, (hnear hi hj).2, ?_⟩
  intro p hp hd
  change p ≤ B
  by_contra! hpB
  rcases hp.dvd_mul.mp hd with hpU | hpV
  · have hpX : p ∣ x + i := (hp.dvd_mul.mp hpU).resolve_left (by
      intro htwo
      have := Nat.le_of_dvd (show 0 < 2 by decide) htwo
      dsimp [B] at hpB
      omega)
    obtain ⟨j', hj', hpY⟩ := match_prime hp hi hpX heq
    exact hiNo j' hj' (nearby_dvd_eq hpU hpY (hnear hi hj').1 (hnear hi hj').2 hpB)
  · obtain ⟨i', hi', hpX⟩ := match_prime hp hj hpV heq.symm
    have he := nearby_dvd_eq (hpX.mul_left 2) hpV (hnear hi' hj).1 (hnear hi' hj).2 hpB
    omega

/-- Bounded nonzero differences between positive smooth integers have bounded solutions. -/
def H1 : Prop :=
  ∀ B D : ℕ, ∃ M : ℕ, ∀ u v : ℕ, 0 < u → 0 < v → u ≠ v →
    u ≤ v + D → v ≤ u + D → (∀ p : ℕ, p.Prime → p ∣ u * v → p ≤ B) → u ≤ M

/-- Fixed lengths admit a cover of all collisions by two strips of bounded width. -/
def H2 : Prop :=
  ∀ k l : ℕ, 3 ≤ l → l ≤ k → ∃ D : ℕ,
    ∀ x y : ℕ, x + k ≤ y → y ≤ 2 * (x + k) →
      (∏ i ∈ Icc 1 k, (x + i)).primeFactors = (∏ j ∈ Icc 1 l, (y + j)).primeFactors →
      y - (x + k) ≤ D ∨ 2 * (x + k) - y ≤ D

theorem main : H1 → H2 → type_of% @Erdos931.erdos_931.variants.additional_condition := by
  intro h₁ h₂ k l hl hk
  obtain ⟨D, hD⟩ := h₂ k l hl hk
  let B := D + 2 * k + l
  obtain ⟨M, hM⟩ := h₁ B (max B 1)
  apply ((Set.finite_Iic M).prod (Set.finite_Iic (2 * (M + k)))).subset
  rintro ⟨x, y⟩ ⟨hsep, hy, heq⟩
  change x ≤ M ∧ y ≤ 2 * (M + k)
  have hx : x ≤ M := by
    rcases hD x y hsep hy heq with hlo | hhi
    · have hh := hM (x + 1) (x + 2) (by omega) (by omega) (by omega) (by omega)
        (by have := le_max_right B 1; omega) (fun p hp hd =>
          (lower_strip_pair (by omega) hsep hlo heq p hp hd).trans (by dsimp [B]; omega))
      omega
    · obtain ⟨u, v, hxu, hu, hv, hne, huv, hvu, hsm⟩ := upper_strip_pair (by omega) hk hy hhi heq
      exact hxu.trans (hM u v hu hv hne (huv.trans (Nat.add_le_add_left (le_max_left B 1) v))
        (hvu.trans (Nat.add_le_add_left (le_max_left B 1) u)) hsm)
  exact ⟨hx, by omega⟩

/-- Finiteness implies a uniform strip width. -/
theorem lossless (h : type_of% @Erdos931.erdos_931.variants.additional_condition) : H2 := by
  intro k l hl hk
  have hf := (h k l hl hk).image Prod.snd
  obtain ⟨D, hD⟩ := hf.bddAbove
  refine ⟨D, fun x y hsep hy heq => Or.inl ?_⟩
  have hyD : y ≤ D := hD ⟨(x, y), ⟨hsep, hy, heq⟩, rfl⟩
  exact (Nat.sub_le y (x + k)).trans hyD

end OMA.R_Erdos931_erdos_931_variants_additional_condition_R2
