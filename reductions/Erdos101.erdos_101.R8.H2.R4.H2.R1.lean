import OMAReductions.R_Erdos101_erdos_101_R8_H2_R4
import Mathlib

/-!
# Bilateral `(2, 2)` Concyclic Cross-Chord Double-Counting & Rich-Pair Extraction (`R8.H2.R4.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R8_H2_R4.H2` (subquadratic sparsity of balanced `(2, 2)`
chord-matched four-point origin-circle cores `(Sstar, A, B, U')`) by proving unconditionally the
exact cross-chord incidence and cherry double-counting identities on `(A, B)`:

1. **Exact `(2, 2)` circle degree sum (`sum_deg_A_eq_two_mul`)**:
   because every circle `u ∈ U'` meets `A` in exactly `2` points,
   `∑ p ∈ A, deg_{U'}(p) = 2 * |U'|`.
2. **Exact cross-chord doubling (`card_B_neighbors_eq_two_mul_deg`)**:
   each circle `u ∈ U'` through `p ∈ A` hits `2` points of `B`, and by unique origin-circle
   determination (`origin_circle_unique_of_pair`), distinct circles `u1 ≠ u2 ∈ U'` through `p ∈ A`
   hit disjoint pairs of `B`. Thus `N_B(p) := {q ∈ B | ∃ u ∈ U', p, q lie on circle u}` has exact
   cardinality `2 * deg_{U'}(p)`.
3. **Exact `B`-codegree double-counting (`sum_codeg_B_eq`)**:
   summing common `A`-neighbor counts `codeg(q1, q2)` over `(q1, q2) ∈ B.offDiag` equals
   `∑ p ∈ A, (2 * deg_{U'}(p)) * (2 * deg_{U'}(p) - 1)`. When `|U'| ≥ δ * |Sstar|^2` and
   `|Sstar| ≥ 2 / δ`, this sum is at least `4 * δ ^ 2 * |Sstar| ^ 3`.

This splits `R8.H2.R4.H2` cleanly into:
- `H1`: finite weighted averaging extraction of `(α / 2) * n ^ 2` pairs of weight `≥ (α / 2) * n`
  from total weight `≥ α * n ^ 3`;
- `H2`: absence of `2 * δ ^ 2 * |Sstar| ^ 2` rich ordered pairs `(q1, q2) ∈ B.offDiag` each
  sharing `2 * δ ^ 2 * |Sstar|` common `A`-neighbors through origin-passing circles `U'`.
-/

namespace OMA.R_Erdos101_erdos_101_R8_H2_R4_H2_R1

open EuclideanGeometry Finset
open OMA.R_Erdos101_erdos_101_R8_H2_R4 (origin_circle_unique_of_pair)
open scoped BigOperators Classical

/-- Finite weighted averaging extraction: if `|S| ≤ n^2`, every `x ∈ S` has weight `w x ≤ n`,
and `∑ x ∈ S, w x ≥ α * n^3`, then at least `(α / 2) * n^2` elements satisfy `w x ≥ (α / 2) * n`. -/
def H1 : Prop :=
  ∀ (α : ℝ) (n : ℕ) (S : Finset (ℝ² × ℝ²)) (w : ℝ² × ℝ² → ℕ),
    0 < α → 0 < n →
    (S.card : ℝ) ≤ (n : ℝ) ^ 2 →
    (∀ x ∈ S, w x ≤ n) →
    α * (n : ℝ) ^ 3 ≤ ∑ x ∈ S, (w x : ℝ) →
    (α / 2) * (n : ℝ) ^ 2 ≤
      ((S.filter (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ))).card : ℝ)

/-- Rich-pair sparsity core for `(2, 2)` concyclic origin-circle configurations: no large dense
core with `|U'| ≥ δ * |Sstar|^2` can admit `2 * δ ^ 2 * |Sstar| ^ 2` ordered pairs `(q1, q2) ∈ B.offDiag`
each sharing `2 * δ ^ 2 * |Sstar|` common `A`-neighbors via circles of `U'`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ N : ℕ,
    ∀ Sstar A B U' : Finset ℝ²,
      N ≤ Sstar.card → (0 : ℝ²) ∉ Sstar →
      A ⊆ Sstar → B ⊆ Sstar → Disjoint A B →
      2 * δ * (Sstar.card : ℝ) ≤ (A.card : ℝ) → 2 * δ * (Sstar.card : ℝ) ≤ (B.card : ℝ) →
      2 * U'.card ≤ A.card * (A.card - 1) → 2 * U'.card ≤ B.card * (B.card - 1) →
      (∀ u : ℝ², u ≠ 0 →
        (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤ 4) →
      (∀ u ∈ U', u ≠ 0 ∧
        (A.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2 ∧
        (B.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2) →
      (∀ q ∈ A ∪ B, δ * (Sstar.card : ℝ) ≤
        ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ)) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (U'.filter (fun u =>
          ∀ q ∈ (A ∪ B).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1),
            MvPolynomial.eval (fun i => ((q 0 ^ 2 + q 1 ^ 2)⁻¹) * q i) P = 0)).card ≤ 3) →
      δ * (Sstar.card : ℝ) ^ 2 ≤ (U'.card : ℝ) →
      ((B.offDiag.filter (fun qq => 2 * δ ^ 2 * (Sstar.card : ℝ) ≤
        ((A.filter (fun p =>
          (∃ u1 ∈ U', p 0 ^ 2 + p 1 ^ 2 = u1 0 * p 0 + u1 1 * p 1 ∧
            qq.1 0 ^ 2 + qq.1 1 ^ 2 = u1 0 * qq.1 0 + u1 1 * qq.1 1) ∧
          (∃ u2 ∈ U', p 0 ^ 2 + p 1 ^ 2 = u2 0 * p 0 + u2 1 * p 1 ∧
            qq.2 0 ^ 2 + qq.2 1 ^ 2 = u2 0 * qq.2 0 + u2 1 * qq.2 1))).card : ℝ))).card : ℝ) <
        2 * δ ^ 2 * (Sstar.card : ℝ) ^ 2

lemma sum_deg_A_eq_two_mul {A U' : Finset ℝ²}
    (hA : ∀ u ∈ U', (A.filter (fun p => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card = 2) :
    ∑ p ∈ A, (U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card = 2 * U'.card := by
  calc ∑ p ∈ A, (U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card
      = ∑ p ∈ A, ∑ u ∈ U', if p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1 then 1 else 0 :=
        Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
    _ = ∑ u ∈ U', ∑ p ∈ A, if p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1 then 1 else 0 := Finset.sum_comm
    _ = ∑ u ∈ U', (A.filter (fun p => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card :=
        Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
    _ = ∑ _u ∈ U', 2 := Finset.sum_congr rfl hA
    _ = 2 * U'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma card_B_neighbors_eq_two_mul_deg {Sstar A B U' : Finset ℝ²}
    (h0 : (0 : ℝ²) ∉ Sstar) (hAsub : A ⊆ Sstar) (hBsub : B ⊆ Sstar) (hdisj : Disjoint A B)
    (hB : ∀ u ∈ U', (B.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2)
    {p : ℝ²} (hp : p ∈ A) :
    (B.filter (fun q => ∃ u ∈ U',
      p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1 ∧
      q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card =
      2 * (U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card := by
  let Up := U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)
  let Bu : ℝ² → Finset ℝ² := fun u => B.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)
  have hp0 : p ≠ 0 := fun h => h0 (h ▸ hAsub hp)
  have hdisj_u : (Up : Set ℝ²).PairwiseDisjoint Bu := by
    intro u1 hu1 u2 hu2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    have hqB : q ∈ B := (Finset.mem_filter.mp hq1).1
    have hq0 : q ≠ 0 := fun h => h0 (h ▸ hBsub hqB)
    have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hqB)
    exact hne (origin_circle_unique_of_pair hp0 hq0 hpq
      (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hq2).2)
  have hunion : B.filter (fun q => ∃ u ∈ U',
      p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1 ∧
      q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) = Up.biUnion Bu := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_biUnion, Up, Bu]
    constructor
    · rintro ⟨hqB, u, huU, hup, huq⟩; exact ⟨u, ⟨huU, hup⟩, hqB, huq⟩
    · rintro ⟨u, ⟨huU, hup⟩, hqB, huq⟩; exact ⟨hqB, u, huU, hup, huq⟩
  rw [hunion, Finset.card_biUnion hdisj_u,
    Finset.sum_congr rfl fun u hu => hB u (Finset.mem_filter.mp hu).1,
    Finset.sum_const, smul_eq_mul, mul_comm]

lemma sum_codeg_B_eq {Sstar A B U' : Finset ℝ²}
    (h0 : (0 : ℝ²) ∉ Sstar) (hAsub : A ⊆ Sstar) (hBsub : B ⊆ Sstar) (hdisj : Disjoint A B)
    (hB : ∀ u ∈ U', (B.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2) :
    ∑ qq ∈ B.offDiag,
        (A.filter (fun p =>
          (∃ u1 ∈ U', p 0 ^ 2 + p 1 ^ 2 = u1 0 * p 0 + u1 1 * p 1 ∧
            qq.1 0 ^ 2 + qq.1 1 ^ 2 = u1 0 * qq.1 0 + u1 1 * qq.1 1) ∧
          (∃ u2 ∈ U', p 0 ^ 2 + p 1 ^ 2 = u2 0 * p 0 + u2 1 * p 1 ∧
            qq.2 0 ^ 2 + qq.2 1 ^ 2 = u2 0 * qq.2 0 + u2 1 * qq.2 1))).card =
      ∑ p ∈ A, (2 * (U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card) *
        (2 * (U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card - 1) := by
  calc
    ∑ qq ∈ B.offDiag,
        (A.filter (fun p =>
          (∃ u1 ∈ U', p 0 ^ 2 + p 1 ^ 2 = u1 0 * p 0 + u1 1 * p 1 ∧
            qq.1 0 ^ 2 + qq.1 1 ^ 2 = u1 0 * qq.1 0 + u1 1 * qq.1 1) ∧
          (∃ u2 ∈ U', p 0 ^ 2 + p 1 ^ 2 = u2 0 * p 0 + u2 1 * p 1 ∧
            qq.2 0 ^ 2 + qq.2 1 ^ 2 = u2 0 * qq.2 0 + u2 1 * qq.2 1))).card
        = ∑ qq ∈ B.offDiag, ∑ p ∈ A,
            if (∃ u1 ∈ U', p 0 ^ 2 + p 1 ^ 2 = u1 0 * p 0 + u1 1 * p 1 ∧
                qq.1 0 ^ 2 + qq.1 1 ^ 2 = u1 0 * qq.1 0 + u1 1 * qq.1 1) ∧
               (∃ u2 ∈ U', p 0 ^ 2 + p 1 ^ 2 = u2 0 * p 0 + u2 1 * p 1 ∧
                qq.2 0 ^ 2 + qq.2 1 ^ 2 = u2 0 * qq.2 0 + u2 1 * qq.2 1)
            then 1 else 0 := Finset.sum_congr rfl fun qq _ => by rw [Finset.card_filter]
    _ = ∑ p ∈ A, ∑ qq ∈ B.offDiag,
            if (∃ u1 ∈ U', p 0 ^ 2 + p 1 ^ 2 = u1 0 * p 0 + u1 1 * p 1 ∧
                qq.1 0 ^ 2 + qq.1 1 ^ 2 = u1 0 * qq.1 0 + u1 1 * qq.1 1) ∧
               (∃ u2 ∈ U', p 0 ^ 2 + p 1 ^ 2 = u2 0 * p 0 + u2 1 * p 1 ∧
                qq.2 0 ^ 2 + qq.2 1 ^ 2 = u2 0 * qq.2 0 + u2 1 * qq.2 1)
            then 1 else 0 := Finset.sum_comm
    _ = ∑ p ∈ A, (B.filter (fun q => ∃ u ∈ U',
          p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1 ∧
          q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).offDiag.card := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.card_filter]; congr 1; ext ⟨q1, q2⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag]; tauto
    _ = ∑ p ∈ A, (2 * (U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card) *
          (2 * (U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card - 1) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.offDiag_card, card_B_neighbors_eq_two_mul_deg h0 hAsub hBsub hdisj hB hp]
          set d := 2 * (U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card
          cases d with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.mul_succ, Nat.add_sub_cancel]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R8_H2_R4.H2 := by
  intro havg hcore δ hδ hδ4
  obtain ⟨N0, hN0⟩ := hcore δ hδ hδ4
  refine ⟨max N0 (Nat.ceil (2 / δ) + 1), ?_⟩
  intro Sstar A B U' hS h0 hAsub hBsub hdisj hAc hBc hUA hUB hcap4 h22 hdeg hcub
  by_contra hnotlt
  have hUge : δ * (Sstar.card : ℝ) ^ 2 ≤ (U'.card : ℝ) := le_of_not_gt hnotlt
  have hSge_ceil : (Nat.ceil (2 / δ) + 1 : ℕ) ≤ Sstar.card := (le_max_right _ _).trans hS
  have hSpos_nat : 0 < Sstar.card := by omega
  have h2d_le_S : 2 / δ ≤ (Sstar.card : ℝ) := by
    have h1 := Nat.le_ceil (2 / δ)
    have h2 : (Nat.ceil (2 / δ) : ℝ) ≤ (Sstar.card : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (2 / δ) ≤ Sstar.card)
    exact h1.trans h2
  have hδS_ge2 : 2 ≤ δ * (Sstar.card : ℝ) := by
    have := mul_le_mul_of_nonneg_left h2d_le_S hδ.le
    rwa [mul_div_cancel₀ 2 hδ.ne'] at this
  have hrich_lt := hN0 Sstar A B U' ((le_max_left _ _).trans hS) h0 hAsub hBsub hdisj hAc hBc
    hUA hUB hcap4 h22 hdeg hcub hUge
  let w : ℝ² × ℝ² → ℕ := fun qq =>
    (A.filter (fun p =>
      (∃ u1 ∈ U', p 0 ^ 2 + p 1 ^ 2 = u1 0 * p 0 + u1 1 * p 1 ∧
        qq.1 0 ^ 2 + qq.1 1 ^ 2 = u1 0 * qq.1 0 + u1 1 * qq.1 1) ∧
      (∃ u2 ∈ U', p 0 ^ 2 + p 1 ^ 2 = u2 0 * p 0 + u2 1 * p 1 ∧
        qq.2 0 ^ 2 + qq.2 1 ^ 2 = u2 0 * qq.2 0 + u2 1 * qq.2 1))).card
  have hsum_nat := sum_codeg_B_eq h0 hAsub hBsub hdisj (fun u hu => (h22 u hu).2.2)
  have hsum_real : 4 * δ ^ 2 * (Sstar.card : ℝ) ^ 3 ≤ ∑ qq ∈ B.offDiag, (w qq : ℝ) := by
    have hcast : ∑ qq ∈ B.offDiag, (w qq : ℝ) =
        ∑ p ∈ A, (2 * ((U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card : ℝ)) *
          (2 * ((U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card : ℝ) - 1) := by
      rw [← Nat.cast_sum, hsum_nat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hd_lo : δ * (Sstar.card : ℝ) ≤
          ((U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card : ℝ) :=
        hdeg p (Finset.mem_union_left _ hp)
      have h2d_ge1 : 1 ≤ 2 * (U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card := by
        by_contra hlt1
        have hdz : (U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card = 0 := by omega
        rw [hdz] at hd_lo; norm_num at hd_lo; linarith
      rw [Nat.cast_mul, Nat.cast_sub h2d_ge1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    have hterm : ∀ p ∈ A,
        (δ * (Sstar.card : ℝ)) *
            (2 * ((U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card : ℝ)) ≤
          (2 * ((U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card : ℝ)) *
            (2 * ((U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card : ℝ) - 1) := by
      intro p hp
      have hd_lo := hdeg p (Finset.mem_union_left _ hp)
      nlinarith
    have hsum_ge := Finset.sum_le_sum hterm
    have hsum_A : ∑ p ∈ A, (2 * ((U'.filter (fun u => p 0 ^ 2 + p 1 ^ 2 = u 0 * p 0 + u 1 * p 1)).card : ℝ)) =
        4 * (U'.card : ℝ) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, sum_deg_A_eq_two_mul (fun u hu => (h22 u hu).2.1),
        Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [← Finset.mul_sum, hsum_A] at hsum_ge
    nlinarith
  have hS_le : (B.offDiag.card : ℝ) ≤ (Sstar.card : ℝ) ^ 2 := by
    have h1 : B.offDiag.card ≤ B.card * B.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have h2 : B.card ≤ Sstar.card := Finset.card_le_card hBsub
    have h3 : B.offDiag.card ≤ Sstar.card * Sstar.card := h1.trans (Nat.mul_le_mul h2 h2)
    have h4 : (B.offDiag.card : ℝ) ≤ ((Sstar.card * Sstar.card : ℕ) : ℝ) := Nat.cast_le.mpr h3
    simpa [sq] using h4
  have hw_le : ∀ qq ∈ B.offDiag, w qq ≤ Sstar.card := fun qq _ =>
    (Finset.card_filter_le _ _).trans (Finset.card_le_card hAsub)
  have hrich_ge := havg (4 * δ ^ 2) Sstar.card B.offDiag w (by positivity) hSpos_nat hS_le hw_le hsum_real
  have hhalf : (4 * δ ^ 2) / 2 = 2 * δ ^ 2 := by ring
  rw [hhalf] at hrich_ge
  exact not_le_of_gt hrich_lt hrich_ge

end OMA.R_Erdos101_erdos_101_R8_H2_R4_H2_R1
