import OMAReductions.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# The n = 10 step reduces to one claim about lists of units modulo a prime

Target: `H1` of arxiv-1811.10503.R2.H2.R1.H2.R1.H1.R1.H2.R1: a set `R` of 8 units of `ZMod m` (fully blocked,
`1 ∈ R`), where `m < 10^8`, every prime factor of `m` exceeds 11 and `m ∣ 10^l - k_1 ⋯ k_l`, and any
`E ⊆ [1, 10]` with `|E| = 8` and `1 ∈ E`, needs a bijection `e : R → E` with distinct products `x * e x`.

Proved here (`main`): choose a prime `p ∣ m`; it exceeds 11 by hypothesis. Reducing `R` modulo `p` gives a list
`A` of 8 units of `ZMod p`, possibly with repeated values. A bijection onto `E` whose products `A i * e i` are
distinct modulo `p` also has distinct products in `ZMod m`, because `ZMod.castHom` is a ring hom. Blocking,
`1 ∈ R` and the factorization of `m` are no longer needed.

What remains is the same claim for lists of 8 units modulo a prime `p`, split at 23:
* `H1`: `p ∈ {13, 17, 19}`. Finite. An exhaustive computer search over all lists (up to scaling) and all 36
  sets `E` finds a good bijection in every case; this is not yet in Lean.
* `H2`: the primes `23 ≤ p < 10^8` that divide some `10^l - k_1 ⋯ k_l` (`2 ≤ l ≤ 8`, `1 ≤ k_i ≤ 9`), i.e. the
  primes that can divide `m`. For lists of 8 distinct units, the twisted permanent criterion of
  Dasgupta–Károlyi–Serra–Szegedy (used in arxiv-1811.10503.R2.H2.R1.H1.R1.H1.R1) applies with a twist
  `d ∈ {1, 3, 5, 7}` at every such prime by our computation. Lists with repeated values are the open part;
  random tests up to `p = 10007` found no counterexample.
-/

namespace OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-- Small-prime case: for `p ∈ {13, 17, 19}` prime, for every multiset `A` of 8 units of `ZMod p`
and every 8-element `E ⊆ [1,10]` with `1 ∈ E`, there is an injective `e : Fin 8 → E`
such that the products `A i * e i` are pairwise distinct in `ZMod p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 < p → p < 23 →
    ∀ A : Fin 8 → ZMod p, (∀ i, IsUnit (A i)) →
      ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 10 → E.card = 8 → 1 ∈ E →
        ∃ e : Fin 8 → E, Function.Injective e ∧
          Function.Injective (fun i : Fin 8 => A i * ((e i).val : ZMod p))

/-- Large-prime case: the same multiset claim at every prime `23 ≤ p < 10^8` that divides some
`10^l - k_1 ⋯ k_l` with `2 ≤ l ≤ 8` and digits `1 ≤ k_i ≤ 9` (finitely many primes). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 23 ≤ p → p < 10 ^ 8 →
    (∃ l : ℕ, 2 ≤ l ∧ l ≤ 8 ∧ ∃ k : Fin l → Fin 10, (∀ i, 1 ≤ (k i).val) ∧
      p ∣ 10 ^ l - ∏ i, (k i).val) →
    ∀ A : Fin 8 → ZMod p, (∀ i, IsUnit (A i)) →
      ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 10 → E.card = 8 → 1 ∈ E →
        ∃ e : Fin 8 → E, Function.Injective e ∧
          Function.Injective (fun i : Fin 8 => A i * ((e i).val : ZMod p))

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro hH1 hH2 m R hRcard hcond _h1R hunit _hblock E hEsub hEcard h1E
  have hm1 : m ≠ 1 := by
    intro h
    subst h
    have hc := Finset.card_le_univ (s := R)
    simp at hc
    omega
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  have hp11 : 11 < p := by
    have h := hcond.2.2.1 p hp hpm
    omega
  have hE8 : E.card = 8 := hEcard.trans hRcard
  let g : Fin 8 ≃ ↥R := (Equiv.cast (congrArg Fin hRcard)).symm.trans (Finset.equivFin R).symm
  let A : Fin 8 → ZMod p := fun i => ZMod.castHom hpm (ZMod p) ((g i) : ZMod m)
  have hAunit : ∀ i, IsUnit (A i) := by
    intro i
    obtain ⟨u, hu⟩ := hunit (g i) (g i).property
    refine ⟨Units.map (ZMod.castHom hpm (ZMod p)).toMonoidHom u, ?_⟩
    simp [← hu, A]
  obtain ⟨e, he, hprod⟩ :=
    if hp23 : p < 23 then hH1 p hp hp11 hp23 A hAunit E hEsub hE8 h1E
    else by
      have hmlt : m < 10 ^ 8 := by
        have h := hcond.2.1
        rwa [hRcard] at h
      have hpm' : p ≤ m := Nat.le_of_dvd hcond.1 hpm
      obtain ⟨l, hl2, k, hk1, hdvd⟩ := hcond.2.2.2
      have hl9 := l.isLt
      exact hH2 p hp (by omega) (by omega) ⟨l.val, hl2, by omega, k, hk1, dvd_trans hpm hdvd⟩
        A hAunit E hEsub hE8 h1E
  have key : ∀ z : ↥R, A (g.symm z) * ((e (g.symm z)).val : ZMod p) =
      ZMod.castHom hpm (ZMod p) ((z : ZMod m) * ((e (g.symm z)).val : ZMod m)) := by
    intro z
    simp [A, map_mul, Equiv.apply_symm_apply]
  have hprod' : ∀ i j : Fin 8,
      A i * ((e i).val : ZMod p) = A j * ((e j).val : ZMod p) → i = j := by
    intro i j h
    exact hprod h
  have h2 : Function.Injective
      (fun z : ↥R => ZMod.castHom hpm (ZMod p) ((z : ZMod m) * ((e (g.symm z)).val : ZMod m))) := by
    intro z1 z2 hz
    refine g.symm.injective (hprod' _ _ ?_)
    rw [key z1, key z2]
    exact hz
  refine ⟨fun x => e (g.symm x), fun x y hxy => g.symm.injective (he hxy), ?_⟩
  intro x y hxy
  exact h2 (congrArg (ZMod.castHom hpm (ZMod p)) hxy)

end OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1