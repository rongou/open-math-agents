import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1
import Mathlib


/-!
# Bisection-Free Reduction of the Near-Boundary Overlap Estimate (Green 91)

Reduces `OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1.H2` into two
independent statements:

* `H1` (elementary binomial tail bound): the sum of `C(m, k)^2` over near-boundary overlaps
  `k < m / 100` or `k > m - m / 100` is eventually at most `(6 / 5) ^ m` (asymptotic base
  `exp(2 * H_e(1/100)) ≈ 1.1185 < 1.2`).
* `H2` (bisection-free minimum-degree first-moment bound, MSS24 Lemma 3.2 at margin `1 / 100`):
  the number of graphs `G` on `2 * m` vertices whose minimum degree is at least `m + sqrt m / 100`,
  multiplied by `C(2m, m) / 2^C(2m, 2)`, is eventually at least `(6 / 5) ^ m` (asymptotic base
  `≈ 1.468 > 1.2`).

Inside this file we prove unconditionally that for every bisection `s : Finset (Fin (2 * m))` with
`s.card = m`, cross-edge complementation `flipCut s` is an involutive bijection on
`SimpleGraph (Fin (2 * m))` satisfying
`friendliness G s v = ((flipCut s G).degree v : ℤ) - (m : ℤ)` for every vertex `v`, completely
eliminating the bisection parameter `s` and `Green91.friendliness` from the counting problem.
-/

namespace OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1_H2_R1

open Green91 Finset Filter
open scoped Classical

/-- Elementary near-boundary binomial square-sum bound: the overlap weight outside
`[m / 100, m - m / 100]` is eventually at most `(6 / 5) ^ m`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    (∑ k ∈ (range (m + 1)).filter (fun k : ℕ => k < m / 100 ∨ m - m / 100 < k),
      (m.choose k : ℝ) ^ 2) ≤ ((6 : ℝ) / 5) ^ m

/-- Bisection-free `G(2m, 1/2)` minimum-degree first-moment bound (MSS24 Lemma 3.2 at margin
`1 / 100`): `C(2m, m)` times the fraction of graphs on `Fin (2 * m)` with all degrees at least
`m + (1 / 100) * sqrt m` is eventually at least `(6 / 5) ^ m`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    ((6 : ℝ) / 5) ^ m * (2 : ℝ) ^ ((2 * m).choose 2) ≤
      ((2 * m).choose m : ℝ) *
        ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
          ∀ v : Fin (2 * m),
            (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m ≤ (G.degree v : ℝ)).card : ℝ)

section FlipCut

/-- Cross-edge complementation relative to a vertex subset `s`: keeps edges within `s` and within
`sᶜ`, and complements all edges between `s` and `sᶜ`. -/
private def flipCut {n : ℕ} (s : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ if (u ∈ s ↔ v ∈ s) then G.Adj u v else ¬ G.Adj u v
  symm := ⟨fun u v h => by
    refine ⟨h.1.symm, ?_⟩
    have hiff : (u ∈ s ↔ v ∈ s) ↔ (v ∈ s ↔ u ∈ s) := Iff.comm
    by_cases hs : u ∈ s ↔ v ∈ s
    · rw [if_pos (hiff.mp hs)]
      rw [if_pos hs] at h
      exact G.symm.symm _ _ h.2
    · rw [if_neg (fun h' => hs (hiff.mpr h'))]
      rw [if_neg hs] at h
      exact fun hadj => h.2 (G.symm.symm _ _ hadj)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma flipCut_involutive {n : ℕ} (s : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    flipCut s (flipCut s G) = G := by
  ext u v
  simp only [flipCut]
  by_cases hne : u = v
  · subst hne
    simp [G.loopless.irrefl u]
  · by_cases hs : u ∈ s ↔ v ∈ s
    · simp [hne, hs]
    · simp [hne, hs]

private lemma card_opp {m : ℕ} (s : Finset (Fin (2 * m))) (hs : s.card = m) (v : Fin (2 * m)) :
    (univ.filter fun w : Fin (2 * m) => ¬ (w ∈ s ↔ v ∈ s)).card = m := by
  by_cases hv : v ∈ s
  · have heq : (univ.filter fun w : Fin (2 * m) => ¬ (w ∈ s ↔ v ∈ s)) = univ \ s := by
      ext w
      simp [hv]
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, hs]
    omega
  · have heq : (univ.filter fun w : Fin (2 * m) => ¬ (w ∈ s ↔ v ∈ s)) = s := by
      ext w
      simp [hv]
    rw [heq, hs]

private lemma friendliness_eq_flipCut_degree_sub {m : ℕ} (s : Finset (Fin (2 * m)))
    (hs : s.card = m) (G : SimpleGraph (Fin (2 * m))) (v : Fin (2 * m)) :
    friendliness G s v = (((flipCut s G).degree v : ℕ) : ℤ) - (m : ℤ) := by
  unfold friendliness
  have hdeg : (flipCut s G).degree v = (univ.filter fun w => (flipCut s G).Adj v w).card := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborSet]
  rw [hdeg]
  let S := univ.filter fun w : Fin (2 * m) => (flipCut s G).Adj v w
  have hsplit : S.card =
      (S.filter fun w => w ∈ s ↔ v ∈ s).card + (S.filter fun w => ¬ (w ∈ s ↔ v ∈ s)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hS : ∀ w, w ∈ S ↔ v ≠ w ∧ if (v ∈ s ↔ w ∈ s) then G.Adj v w else ¬ G.Adj v w := fun w => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hsame : (S.filter fun w => w ∈ s ↔ v ∈ s) =
      univ.filter (fun w => G.Adj v w ∧ (w ∈ s ↔ v ∈ s)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS]
    constructor
    · rintro ⟨⟨_, hadj⟩, hiff⟩
      rw [if_pos hiff.symm] at hadj
      exact ⟨hadj, hiff⟩
    · rintro ⟨hadj, hiff⟩
      exact ⟨⟨G.ne_of_adj hadj, by rw [if_pos hiff.symm]; exact hadj⟩, hiff⟩
  let opp := univ.filter fun w : Fin (2 * m) => ¬ (w ∈ s ↔ v ∈ s)
  let oppAdj := univ.filter fun w : Fin (2 * m) => G.Adj v w ∧ ¬ (w ∈ s ↔ v ∈ s)
  have hopp_mem : ∀ w, w ∈ opp ↔ ¬ (w ∈ s ↔ v ∈ s) := fun w => by simp [opp]
  have hoppAdj_mem : ∀ w, w ∈ oppAdj ↔ G.Adj v w ∧ ¬ (w ∈ s ↔ v ∈ s) := fun w => by simp [oppAdj]
  have hsub : oppAdj ⊆ opp := by
    intro w hw
    exact (hopp_mem w).mpr ((hoppAdj_mem w).mp hw).2
  have hopp : (S.filter fun w => ¬ (w ∈ s ↔ v ∈ s)) = opp \ oppAdj := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_sdiff, hS, hopp_mem, hoppAdj_mem]
    constructor
    · rintro ⟨⟨_, hadj⟩, hiff⟩
      have hiff' : ¬ (v ∈ s ↔ w ∈ s) := fun h => hiff h.symm
      rw [if_neg hiff'] at hadj
      exact ⟨hiff, fun h => hadj h.1⟩
    · rintro ⟨hiff, hnot⟩
      have hne : v ≠ w := by
        intro heq
        subst heq
        exact hiff Iff.rfl
      have hiff' : ¬ (v ∈ s ↔ w ∈ s) := fun h => hiff h.symm
      exact ⟨⟨hne, by rw [if_neg hiff']; exact fun hadj => hnot ⟨hadj, hiff⟩⟩, hiff⟩
  have hopp_card : (S.filter fun w => ¬ (w ∈ s ↔ v ∈ s)).card = m - oppAdj.card := by
    rw [hopp, Finset.card_sdiff_of_subset hsub, card_opp s hs v]
  have hle : oppAdj.card ≤ m := by
    have h := Finset.card_le_card hsub
    rwa [card_opp s hs v] at h
  have hnat : (univ.filter fun w => G.Adj v w ∧ (w ∈ s ↔ v ∈ s)).card + (m - oppAdj.card) =
      S.card := by
    rw [← hsame, ← hopp_card]
    exact hsplit.symm
  dsimp only [S, oppAdj] at hnat hle
  omega

private lemma card_friendly_eq_card_minDegree {m : ℕ} (s : Finset (Fin (2 * m)))
    (hs : s.card = m) :
    (univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
        ∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ)).card =
      (univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
        ∀ v : Fin (2 * m), (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m ≤ (G.degree v : ℝ)).card := by
  refine Finset.card_bij (fun G _ => flipCut s G) ?_ ?_ ?_
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
    intro v
    have hv := hG v
    rw [friendliness_eq_flipCut_degree_sub s hs G v] at hv
    push_cast at hv
    linarith
  · intro G₁ _ G₂ _ heq
    have h := congrArg (flipCut s) heq
    simpa only [flipCut_involutive] using h
  · intro H hH
    refine ⟨flipCut s H, ?_, flipCut_involutive s H⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
    intro v
    have hv := hH v
    rw [friendliness_eq_flipCut_degree_sub s hs (flipCut s H) v, flipCut_involutive]
    push_cast
    linarith

end FlipCut

theorem main : H1 → H2 → OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro hbinom hdeg
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [hbinom, hdeg] with m hm₁ hm₂
  intro s hs
  rw [one_mul, card_friendly_eq_card_minDegree s hs]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((2 * m).choose 2) := by positivity
  rw [le_div_iff₀ h2pos]
  calc
    (∑ k ∈ (range (m + 1)).filter (fun k : ℕ => k < m / 100 ∨ m - m / 100 < k),
        (m.choose k : ℝ) ^ 2) * (2 : ℝ) ^ ((2 * m).choose 2)
      ≤ ((6 : ℝ) / 5) ^ m * (2 : ℝ) ^ ((2 * m).choose 2) :=
        mul_le_mul_of_nonneg_right hm₁ h2pos.le
    _ ≤ ((2 * m).choose m : ℝ) *
        ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
          ∀ v : Fin (2 * m),
            (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m ≤ (G.degree v : ℝ)).card : ℝ) := hm₂

end OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1_H2_R1

open Finset Filter

namespace Green91H1Proof

private lemma choose_le_pow_u2 (m j : ℕ) (hj : j ≤ m / 100) :
    (m.choose j : ℝ) ≤ ((101 : ℝ) / 100) ^ m * (100 : ℝ) ^ (m / 100) := by
  have hjm : j ≤ m := le_trans hj (Nat.div_le_self m 100)
  have hterm : ((1 : ℝ) / 100) ^ j * (m.choose j : ℝ) ≤ ((101 : ℝ) / 100) ^ m := by
    have hbin : ((1 : ℝ) / 100 + 1) ^ m =
        ∑ i ∈ range (m + 1), ((1 : ℝ) / 100) ^ i * (1 : ℝ) ^ (m - i) * (m.choose i : ℝ) :=
      add_pow ((1 : ℝ) / 100) 1 m
    have hmem : j ∈ range (m + 1) := mem_range.mpr (Nat.lt_succ_of_le hjm)
    have hle := single_le_sum
      (f := fun i => ((1 : ℝ) / 100) ^ i * (1 : ℝ) ^ (m - i) * (m.choose i : ℝ))
      (fun i _ => by positivity) hmem
    rw [← hbin] at hle
    have h101 : ((1 : ℝ) / 100 + 1) = (101 : ℝ) / 100 := by norm_num
    rw [h101, one_pow, mul_one] at hle
    exact hle
  have h100j : (m.choose j : ℝ) ≤ ((101 : ℝ) / 100) ^ m * (100 : ℝ) ^ j := by
    have hmul := mul_le_mul_of_nonneg_right hterm (by positivity : (0 : ℝ) ≤ (100 : ℝ) ^ j)
    have hcancel : ((1 : ℝ) / 100) ^ j * (m.choose j : ℝ) * (100 : ℝ) ^ j = (m.choose j : ℝ) := by
      calc ((1 : ℝ) / 100) ^ j * (m.choose j : ℝ) * (100 : ℝ) ^ j
          = (((1 : ℝ) / 100) * 100) ^ j * (m.choose j : ℝ) := by rw [mul_pow]; ring
        _ = (m.choose j : ℝ) := by norm_num
    rwa [hcancel] at hmul
  have hpow : (100 : ℝ) ^ j ≤ (100 : ℝ) ^ (m / 100) :=
    pow_le_pow_right₀ (by norm_num) hj
  exact le_trans h100j (mul_le_mul_of_nonneg_left hpow (by positivity))

private lemma tail_sq_le_u2 (m : ℕ) :
    (((101 : ℝ) / 100) ^ m * (100 : ℝ) ^ (m / 100)) ^ 2 ≤ ((7 : ℝ) / 6) ^ m := by
  set t := m / 100
  set r := m % 100
  have hm : m = 100 * t + r := (Nat.div_add_mod m 100).symm
  have hbase : (((101 : ℝ) / 100) ^ 100 * 100) ^ 2 ≤ ((7 : ℝ) / 6) ^ 100 := by norm_num
  have hrem : ((101 : ℝ) / 100) ^ 2 ≤ (7 : ℝ) / 6 := by norm_num
  have h1 : (((101 : ℝ) / 100) ^ m * (100 : ℝ) ^ t) ^ 2 =
      ((((101 : ℝ) / 100) ^ 100 * 100) ^ 2) ^ t * (((101 : ℝ) / 100) ^ 2) ^ r := by
    rw [hm, pow_add, pow_mul]
    have ha : ((((101 : ℝ) / 100) ^ 100) ^ t) ^ 2 = ((((101 : ℝ) / 100) ^ 100) ^ 2) ^ t := by
      rw [← pow_mul, mul_comm t 2, pow_mul]
    have hb : (((101 : ℝ) / 100) ^ r) ^ 2 = (((101 : ℝ) / 100) ^ 2) ^ r := by
      rw [← pow_mul, mul_comm r 2, pow_mul]
    have hc : ((100 : ℝ) ^ t) ^ 2 = ((100 : ℝ) ^ 2) ^ t := by
      rw [← pow_mul, mul_comm t 2, pow_mul]
    rw [mul_pow, mul_pow, ha, hb, hc, mul_pow, mul_pow]
    ring
  rw [h1]
  have h2 : (((((101 : ℝ) / 100) ^ 100 * 100) ^ 2) ^ t) ≤ (((7 : ℝ) / 6) ^ 100) ^ t :=
    pow_le_pow_left₀ (by positivity) hbase t
  have h3 : ((((101 : ℝ) / 100) ^ 2) ^ r) ≤ ((7 : ℝ) / 6) ^ r :=
    pow_le_pow_left₀ (by positivity) hrem r
  calc ((((101 : ℝ) / 100) ^ 100 * 100) ^ 2) ^ t * (((101 : ℝ) / 100) ^ 2) ^ r
      ≤ (((7 : ℝ) / 6) ^ 100) ^ t * ((7 : ℝ) / 6) ^ r :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = ((7 : ℝ) / 6) ^ (100 * t + r) := by rw [pow_add, pow_mul]
    _ = ((7 : ℝ) / 6) ^ m := by rw [← hm]

private lemma linear_le_exp_u2 (m : ℕ) (hm : 200 ≤ m) :
    (m + 1 : ℝ) ≤ ((36 : ℝ) / 35) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_real : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep : ((k + 1 : ℕ) + 1 : ℝ) ≤ ((36 : ℝ) / 35) * ((k : ℝ) + 1) := by
      push_cast
      linarith
    calc ((k + 1 : ℕ) + 1 : ℝ)
        ≤ ((36 : ℝ) / 35) * ((k : ℝ) + 1) := hstep
      _ ≤ ((36 : ℝ) / 35) * ((36 : ℝ) / 35) ^ k :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((36 : ℝ) / 35) ^ (k + 1) := by rw [pow_succ']

end Green91H1Proof

private theorem h_1 :
    OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  rw [OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1]
  rw [Filter.eventually_atTop]
  refine ⟨200, fun m hm => ?_⟩
  let S := (range (m + 1)).filter (fun k : ℕ => k < m / 100 ∨ m - m / 100 < k)
  have hterm : ∀ k ∈ S, (m.choose k : ℝ) ^ 2 ≤ ((7 : ℝ) / 6) ^ m := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
    have hcond : k < m / 100 ∨ m - m / 100 < k := (mem_filter.mp hk).2
    have hch : (m.choose k : ℝ) ≤ ((101 : ℝ) / 100) ^ m * (100 : ℝ) ^ (m / 100) := by
      rcases hcond with hlt | hgt
      · exact Green91H1Proof.choose_le_pow_u2 m k (le_of_lt hlt)
      · rw [← Nat.choose_symm hkm]
        exact Green91H1Proof.choose_le_pow_u2 m (m - k) (by omega)
    calc (m.choose k : ℝ) ^ 2
        ≤ (((101 : ℝ) / 100) ^ m * (100 : ℝ) ^ (m / 100)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hch 2
      _ ≤ ((7 : ℝ) / 6) ^ m := Green91H1Proof.tail_sq_le_u2 m
  have hsum : ∑ k ∈ S, (m.choose k : ℝ) ^ 2 ≤ (S.card : ℝ) * ((7 : ℝ) / 6) ^ m := by
    calc ∑ k ∈ S, (m.choose k : ℝ) ^ 2
        ≤ ∑ _k ∈ S, ((7 : ℝ) / 6) ^ m := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * ((7 : ℝ) / 6) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) ≤ (m + 1 : ℝ) := by
    have hle : S.card ≤ (range (m + 1)).card := Finset.card_filter_le _ _
    rw [Finset.card_range] at hle
    exact_mod_cast hle
  calc ∑ k ∈ S, (m.choose k : ℝ) ^ 2
      ≤ (S.card : ℝ) * ((7 : ℝ) / 6) ^ m := hsum
    _ ≤ (m + 1 : ℝ) * ((7 : ℝ) / 6) ^ m :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ ((36 : ℝ) / 35) ^ m * ((7 : ℝ) / 6) ^ m :=
        mul_le_mul_of_nonneg_right (Green91H1Proof.linear_le_exp_u2 m hm) (by positivity)
    _ = ((6 : ℝ) / 5) ^ m := by rw [← mul_pow]; norm_num

/-!
# Proof of `Green91.green_91.variants.all_friendly.R1.H1.R2.H1.R1.H2.R1.H2.R1.H2`

We prove that for all sufficiently large `m`,
`(6 / 5) ^ m * 2 ^ (2 * m).choose 2 ≤ (2 * m).choose m * |{G : ∀ v, deg_G(v) ≥ m + √m / 100}|`
via an elementary tilt-and-integrate argument on `G(2m, p)` using Harris's inequality,
vertex-neighborhood conditioning, 1D/2D degree-switching double counting, the exact telescoping
truncated-binomial expectation identity, and a closed-form inverse-Mills antiderivative.
-/

namespace Green91H2Proof

open Finset Filter SimpleGraph MeasureTheory
open scoped BigOperators

/- ### Section 1: Elementary exponential bounds and Gaussian inverse Mills ratio -/

private lemma exp_ge_cubic_u4 {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
  have h1 : ∀ x : ℝ, 0 ≤ x → 1 + x ≤ Real.exp x := fun x _ => by linarith [Real.add_one_le_exp x]
  have h2 : ∀ x : ℝ, 0 ≤ x → 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    intro x hx
    let f : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
    have hf : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (Real.exp t - (1 + t)) t := fun t _ => by
      have hd1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp t).fun_sub (hd1.fun_add hd2)
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hf t (interior_subset ht)).deriv]
          linarith [h1 t (interior_subset ht)])
    have := hmono Set.self_mem_Ici hx hx
    simp only [f, Real.exp_zero] at this
    linarith
  let g : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  have hg : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp t - (1 + t + t ^ 2 / 2)) t := fun t _ => by
    have hd1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (t ^ 2 / 2) t :=
      ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
    exact (Real.hasDerivAt_exp t).fun_sub ((hd1.fun_add hd2).fun_add hd3)
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hg t (interior_subset ht)).deriv]
        linarith [h2 t (interior_subset ht)])
  have := hmono Set.self_mem_Ici hu hu
  simp only [g, Real.exp_zero] at this
  linarith


/-- Unnormalized Gaussian density `exp (-x^2 / 2)`. -/
private noncomputable def gpdf (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)

/-- Unnormalized Gaussian CDF `√(π / 2) + ∫_0^z exp (-t^2 / 2) dt`. -/
private noncomputable def Phi (z : ℝ) : ℝ :=
  Real.sqrt (Real.pi / 2) + ∫ t in (0 : ℝ)..z, gpdf t

/-- Inverse Mills ratio `r(z) = exp (-z^2 / 2) / Phi(z)`. -/
private noncomputable def millsR (z : ℝ) : ℝ := gpdf z / Phi z

private lemma gpdf_pos_u4 (x : ℝ) : 0 < gpdf x := Real.exp_pos _

private lemma gpdf_le_one_u4 (x : ℝ) : gpdf x ≤ 1 := by
  unfold gpdf
  rw [Real.exp_le_one_iff]
  nlinarith [sq_nonneg x]

private lemma gpdf_continuous_u4 : Continuous gpdf := by
  unfold gpdf
  fun_prop

private lemma hasDerivAt_gpdf_u4 (x : ℝ) : HasDerivAt gpdf (-x * gpdf x) x := by
  unfold gpdf
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x :=
    (((hasDerivAt_pow 2 x).fun_neg).div_const 2).congr_deriv (by ring)
  exact (h1.exp).congr_deriv (by ring)

private lemma hasDerivAt_Phi_u4 (z : ℝ) : HasDerivAt Phi (gpdf z) z := by
  unfold Phi
  have h := intervalIntegral.integral_hasDerivAt_right
    (gpdf_continuous_u4.intervalIntegrable 0 z)
    (gpdf_continuous_u4.stronglyMeasurableAtFilter _ _)
    gpdf_continuous_u4.continuousAt
  exact h.const_add (Real.sqrt (Real.pi / 2))

private lemma sqrt_pi_div_two_gt_u4 : (1253 / 1000 : ℝ) < Real.sqrt (Real.pi / 2) := by
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  rw [Real.lt_sqrt (by norm_num)]
  linarith

private lemma sqrt_pi_div_two_lt_u4 : Real.sqrt (Real.pi / 2) < (1254 / 1000 : ℝ) := by
  have hpi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  rw [Real.sqrt_lt' (by norm_num)]
  linarith

private lemma Phi_strictMono_u4 : StrictMono Phi :=
  strictMono_of_deriv_pos (fun z => by rw [(hasDerivAt_Phi_u4 z).deriv]; exact gpdf_pos_u4 z)

private lemma Phi_ge_on_neg_u4 {z : ℝ} (hz0 : z ≤ 0) :
    Real.sqrt (Real.pi / 2) + z ≤ Phi z := by
  unfold Phi
  have hsymm : ∫ t in (0 : ℝ)..z, gpdf t = -∫ t in z..(0 : ℝ), gpdf t :=
    intervalIntegral.integral_symm z 0
  rw [hsymm]
  have hint : ∫ t in z..(0 : ℝ), gpdf t ≤ ∫ _t in z..(0 : ℝ), (1 : ℝ) :=
    intervalIntegral.integral_mono_on hz0 (gpdf_continuous_u4.intervalIntegrable z 0)
      intervalIntegrable_const (fun t _ => gpdf_le_one_u4 t)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hint
  linarith

private lemma Phi_pos_u4 {z : ℝ} (hz : -1 ≤ z) : 0 < Phi z := by
  by_cases h0 : z ≤ 0
  · have := Phi_ge_on_neg_u4 h0
    linarith [sqrt_pi_div_two_gt_u4]
  · push Not at h0
    have hlt := Phi_strictMono_u4 h0
    have hPhi0 : Phi 0 = Real.sqrt (Real.pi / 2) := by simp [Phi]
    linarith [sqrt_pi_div_two_gt_u4]

private lemma Phi_le_sqrt_two_pi_u4 (z : ℝ) : Phi z ≤ Real.sqrt (2 * Real.pi) := by
  by_cases hz : z ≤ 0
  · have hle : Phi z ≤ Phi 0 := Phi_strictMono_u4.monotone hz
    have hPhi0 : Phi 0 = Real.sqrt (Real.pi / 2) := by simp [Phi]
    have h2 : Real.sqrt (Real.pi / 2) ≤ Real.sqrt (2 * Real.pi) :=
      Real.sqrt_le_sqrt (by linarith [Real.pi_pos])
    linarith
  · push Not at hz
    unfold Phi
    have hI : ∫ t in (0 : ℝ)..z, gpdf t ≤ ∫ t in Set.Ioi (0 : ℝ), gpdf t := by
      rw [intervalIntegral.integral_of_le hz.le]
      have hint : MeasureTheory.IntegrableOn gpdf (Set.Ioi 0) := by
        have h : (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) = gpdf := by
          ext t; unfold gpdf; congr 1; ring
        rw [← h]
        exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
      exact MeasureTheory.setIntegral_mono_set hint
        (Filter.Eventually.of_forall (fun t => (gpdf_pos_u4 t).le))
        (Filter.Eventually.of_forall (fun t ht => ht.1))
    have hG : ∫ t in Set.Ioi (0 : ℝ), gpdf t = Real.sqrt (Real.pi / 2) := by
      have h : (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) = gpdf := by
        ext t; unfold gpdf; congr 1; ring
      rw [← h, integral_gaussian_Ioi (1 / 2 : ℝ)]
      have h1 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
      rw [h1]
      have h2 : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_div (by positivity)]
        congr 1; ring
      exact h2
    have hsum : Real.sqrt (Real.pi / 2) + Real.sqrt (Real.pi / 2) = Real.sqrt (2 * Real.pi) := by
      have : 2 * Real.sqrt (Real.pi / 2) = Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
        congr 1; ring
      linarith
    linarith

private lemma millsR_pos_u4 {z : ℝ} (hz : -1 ≤ z) : 0 < millsR z :=
  div_pos (gpdf_pos_u4 z) (Phi_pos_u4 hz)

private lemma hasDerivAt_millsR_u4 {z : ℝ} (hz : -1 ≤ z) :
    HasDerivAt millsR (-millsR z * (z + millsR z)) z := by
  unfold millsR
  have hPhi : Phi z ≠ 0 := (Phi_pos_u4 hz).ne'
  exact ((hasDerivAt_gpdf_u4 z).fun_div (hasDerivAt_Phi_u4 z) hPhi).congr_deriv (by
    field_simp [hPhi]; ring)

private lemma hasDerivAt_millsR_deriv_u4 {z : ℝ} (hz : -1 ≤ z) :
    HasDerivAt (fun t => -millsR t * (t + millsR t))
      (millsR z * ((z + millsR z) * (z + 2 * millsR z) - 1)) z := by
  have h1 := hasDerivAt_millsR_u4 hz
  have h2 : HasDerivAt (fun t => t + millsR t) (1 + -millsR z * (z + millsR z)) z :=
    (hasDerivAt_id z).fun_add h1
  exact (h1.fun_neg.fun_mul h2).congr_deriv (by ring)

private lemma Phi_lb_cubic_u4 {y : ℝ} (hy0 : 0 ≤ y) :
    (125 / 100 : ℝ) + y - y ^ 3 / 6 ≤ Phi y := by
  unfold Phi
  have hcont : Continuous (fun t : ℝ => 1 - t ^ 2 / 2) := by fun_prop
  have hsub : ∫ t in (0 : ℝ)..y, (1 - t ^ 2 / 2) ≤ ∫ t in (0 : ℝ)..y, gpdf t := by
    refine intervalIntegral.integral_mono_on hy0 (hcont.intervalIntegrable 0 y)
      (gpdf_continuous_u4.intervalIntegrable 0 y) ?_
    intro t _
    unfold gpdf
    linarith [Real.add_one_le_exp (-(t ^ 2) / 2)]
  have heval : ∫ t in (0 : ℝ)..y, (1 - t ^ 2 / 2) = y - y ^ 3 / 6 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => t - t ^ 3 / 6) (f' := fun t : ℝ => 1 - t ^ 2 / 2)
      (a := 0) (b := y)
      (fun t _ =>
        (hasDerivAt_id t).fun_sub (((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)))
      (hcont.intervalIntegrable 0 y)
    simpa using h
  linarith [sqrt_pi_div_two_gt_u4]

private def dScale_u4 : ℕ := 576 * 40 ^ 9

private def dNat_u4 (k : ℕ) : ℕ :=
  let w := min k 40
  (48 * 40 ^ 6 + 24 * 40 ^ 4 * k ^ 2 + 6 * 40 ^ 2 * k ^ 4 + k ^ 6) *
    (15 * 40 ^ 3 + 12 * 40 ^ 2 * w - 2 * w ^ 3)

private lemma dNat_grid_ok_u4 :
    ∀ k : Fin 80,
      let D := dNat_u4 k.val
      0 < D ∧
      100 * dScale_u4 * ((k.val + 1) * D + 40 * dScale_u4) * ((k.val + 1) * D + 80 * dScale_u4) ≤
        35 * 1600 * D ^ 3 + 100 * 1600 * dScale_u4 * D ^ 2 := by
  decide +kernel

private lemma grid_ineq_real_u4 {k dN dS : ℝ} (hdN : 0 < dN) (hdS : 0 < dS)
    (h : 100 * dS * ((k + 1) * dN + 40 * dS) * ((k + 1) * dN + 80 * dS) ≤
      35 * 1600 * dN ^ 3 + 100 * 1600 * dS * dN ^ 2) :
    (1 / (dN / dS)) * (((k + 1) / 40 + 1 / (dN / dS)) * ((k + 1) / 40 + 2 / (dN / dS)) - 1) ≤
      35 / 100 := by
  have hmul : (160000 : ℝ) * dN ^ 3 *
      ((1 / (dN / dS)) * (((k + 1) / 40 + 1 / (dN / dS)) * ((k + 1) / 40 + 2 / (dN / dS)) - 1)) =
      100 * dS * ((k + 1) * dN + 40 * dS) * ((k + 1) * dN + 80 * dS) -
      100 * 1600 * dS * dN ^ 2 := by
    field_simp [hdS.ne', hdN.ne']
    ring
  have hle2 : (160000 : ℝ) * dN ^ 3 *
      ((1 / (dN / dS)) * (((k + 1) / 40 + 1 / (dN / dS)) * ((k + 1) / 40 + 2 / (dN / dS)) - 1)) ≤
      (160000 : ℝ) * dN ^ 3 * (35 / 100) := by linarith
  exact le_of_mul_le_mul_left hle2 (by positivity)

private lemma millsR_second_deriv_ge2_aux_u4 {y r D0 : ℝ} (hy : 2 ≤ y) (hr0 : 0 ≤ r) (hrD : r ≤ D0⁻¹)
    (hD0 : 0 < D0) (hD0_eq : D0 = (1 + y ^ 2 / 2 + y ^ 4 / 8 + y ^ 6 / 48) * (25 / 12 : ℝ))
    (hfac0 : 0 ≤ (y + r) * (y + 2 * r) - 1) :
    r * ((y + r) * (y + 2 * r) - 1) ≤ 35 / 100 := by
  have hDinv : 0 ≤ D0⁻¹ := inv_nonneg.mpr hD0.le
  have h1 : y + r ≤ y + D0⁻¹ := by linarith
  have h2 : y + 2 * r ≤ y + 2 * D0⁻¹ := by linarith
  have hfac : (y + r) * (y + 2 * r) - 1 ≤ (y + D0⁻¹) * (y + 2 * D0⁻¹) - 1 :=
    sub_le_sub_right (mul_le_mul h1 h2 (by linarith) (by linarith)) 1
  have hstep : r * ((y + r) * (y + 2 * r) - 1) ≤
      D0⁻¹ * ((y + D0⁻¹) * (y + 2 * D0⁻¹) - 1) :=
    mul_le_mul hrD hfac hfac0 hDinv
  have hy2_ge4 : (4 : ℝ) ≤ y ^ 2 := by nlinarith
  have h4 : 4 * y ^ 2 ≤ y ^ 4 := by nlinarith
  have h6 : 28 * y ^ 2 - 48 ≤ y ^ 6 := by
    have hfac6 : 0 ≤ (y ^ 2 - 4) * (y ^ 2 - 2) * (y ^ 2 + 6) := by
      have ha : 0 ≤ y ^ 2 - 4 := by linarith
      have hb : 0 ≤ y ^ 2 - 2 := by linarith
      have hc : 0 ≤ y ^ 2 + 6 := by linarith
      exact mul_nonneg (mul_nonneg ha hb) hc
    linarith [show (y ^ 2 - 4) * (y ^ 2 - 2) * (y ^ 2 + 6) = y ^ 6 - 28 * y ^ 2 + 48 by ring]
  have hD_y2 : 3 * y ^ 2 ≤ D0 := by linarith
  have hD_ge12 : 12 ≤ D0 := by linarith
  have hD_big : (15 / 100 : ℝ) * y ^ 2 + 1 ≤ (35 / 100 : ℝ) * D0 - (y ^ 2 - 1) := by linarith
  have hterm1 : 3 * y * D0 ≤ (15 / 100 : ℝ) * y ^ 2 * D0 ^ 2 := by
    have h1 : 3 ≤ (15 / 100 : ℝ) * y * D0 := by nlinarith
    have h2 : 0 ≤ y * D0 := by nlinarith
    nlinarith
  have hterm2 : 2 ≤ D0 ^ 2 := by nlinarith
  have hpoly : D0 ^ 2 * (y ^ 2 - 1) + 3 * y * D0 + 2 ≤ (35 / 100 : ℝ) * D0 ^ 3 := by
    have hD2_nn : 0 ≤ D0 ^ 2 := sq_nonneg D0
    have hmul_big := mul_le_mul_of_nonneg_left hD_big hD2_nn
    linarith
  have hmul : D0 ^ 3 * (D0⁻¹ * ((y + D0⁻¹) * (y + 2 * D0⁻¹) - 1)) =
      D0 ^ 2 * (y ^ 2 - 1) + 3 * y * D0 + 2 := by
    field_simp [hD0.ne']; ring
  have hle2 : D0 ^ 3 * (D0⁻¹ * ((y + D0⁻¹) * (y + 2 * D0⁻¹) - 1)) ≤ D0 ^ 3 * (35 / 100) := by
    linarith
  have hle3 := le_of_mul_le_mul_left hle2 (pow_pos hD0 3)
  linarith

private lemma millsR_second_deriv_le_u4 {y : ℝ} (hy : -1 / 50 ≤ y) :
    millsR y * ((y + millsR y) * (y + 2 * millsR y) - 1) ≤ 35 / 100 := by
  have hy1 : -1 ≤ y := by linarith
  have hrpos : 0 < millsR y := millsR_pos_u4 hy1
  by_cases hneg : y ≤ 0
  · have hPhi : (1233 / 1000 : ℝ) ≤ Phi y := by
      have := Phi_ge_on_neg_u4 hneg
      linarith [sqrt_pi_div_two_gt_u4]
    have hr : millsR y ≤ 1000 / 1233 := by
      unfold millsR
      rw [div_le_iff₀ (Phi_pos_u4 hy1)]
      linarith [gpdf_le_one_u4 y]
    have hfac : (y + millsR y) * (y + 2 * millsR y) - 1 ≤ (1000 / 1233) * (2 * (1000 / 1233)) - 1 := by
      nlinarith
    have hmul : millsR y * ((y + millsR y) * (y + 2 * millsR y) - 1) ≤
        (1000 / 1233) * ((1000 / 1233) * (2 * (1000 / 1233)) - 1) := by
      by_cases hf : (y + millsR y) * (y + 2 * millsR y) - 1 ≤ 0
      · have h0 : millsR y * ((y + millsR y) * (y + 2 * millsR y) - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hrpos.le hf
        linarith
      · push Not at hf
        exact mul_le_mul hr hfac hf.le (by norm_num)
    linarith
  · push Not at hneg
    let w : ℝ := min y 1
    have hw0 : 0 ≤ w := le_min hneg.le (by norm_num)
    have hw1 : w ≤ 1 := min_le_right y 1
    have hwy : w ≤ y := min_le_left y 1
    have hw3 : w ^ 3 ≤ w := by
      have hw2 : w ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hphi_pos : 0 < (125 / 100 : ℝ) + w - w ^ 3 / 6 := by linarith
    have hPhi_lb : (125 / 100 : ℝ) + w - w ^ 3 / 6 ≤ Phi y := by
      calc (125 / 100 : ℝ) + w - w ^ 3 / 6 ≤ Phi w := Phi_lb_cubic_u4 hw0
        _ ≤ Phi y := Phi_strictMono_u4.monotone hwy
    have hex_lb : 1 + y ^ 2 / 2 + y ^ 4 / 8 + y ^ 6 / 48 ≤ Real.exp (y ^ 2 / 2) := by
      have := exp_ge_cubic_u4 (u := y ^ 2 / 2) (by positivity)
      linarith
    set D : ℝ := (1 + y ^ 2 / 2 + y ^ 4 / 8 + y ^ 6 / 48) * ((125 / 100 : ℝ) + w - w ^ 3 / 6)
    have hD_pos : 0 < D := mul_pos (by positivity) hphi_pos
    have hrinv : D ≤ (millsR y)⁻¹ := by
      unfold millsR gpdf
      rw [inv_div]
      have hneg_eq : -(y ^ 2) / 2 = -(y ^ 2 / 2) := by ring
      rw [hneg_eq, Real.exp_neg, div_inv_eq_mul, mul_comm]
      exact mul_le_mul hex_lb hPhi_lb hphi_pos.le (by positivity)
    have hr_le : millsR y ≤ D⁻¹ := by
      rw [← inv_inv (millsR y)]
      exact inv_anti₀ hD_pos hrinv
    by_cases hpos_fac : (y + millsR y) * (y + 2 * millsR y) - 1 ≤ 0
    · have : millsR y * ((y + millsR y) * (y + 2 * millsR y) - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hrpos.le hpos_fac
      linarith
    · push Not at hpos_fac
      by_cases hy2 : y < 2
      · -- Locate k : Fin 80 such that k / 40 ≤ y ≤ (k + 1) / 40
        let kNat : ℕ := Nat.floor (40 * y)
        have hk_lt : kNat < 80 := by
          have : (kNat : ℝ) < 80 := by
            have h1 : (kNat : ℝ) ≤ 40 * y := Nat.floor_le (by linarith)
            linarith
          exact_mod_cast this
        let k : Fin 80 := ⟨kNat, hk_lt⟩
        set aR : ℝ := (k.val : ℝ) / 40
        set bR : ℝ := ((k.val : ℝ) + 1) / 40
        have hka : aR ≤ y := by
          have h1 : (kNat : ℝ) ≤ 40 * y := Nat.floor_le (by linarith)
          dsimp [aR, k]; linarith
        have hkb : y ≤ bR := by
          have h1 : 40 * y < (kNat : ℝ) + 1 := Nat.lt_floor_add_one (40 * y)
          dsimp [bR, k]; linarith
        have hgrid := dNat_grid_ok_u4 k
        have ha_nonneg : 0 ≤ aR := by dsimp [aR]; positivity
        have hwa : min aR 1 ≤ w := min_le_min_right 1 hka
        have hwa_nonneg : 0 ≤ min aR 1 := le_min ha_nonneg (by norm_num)
        have hwa1 : min aR 1 ≤ 1 := min_le_right _ _
        have hphi_mono : (125 / 100 : ℝ) + min aR 1 - (min aR 1) ^ 3 / 6 ≤
            (125 / 100 : ℝ) + w - w ^ 3 / 6 := by
          have h1 : (min aR 1) ^ 2 + min aR 1 * w + w ^ 2 ≤ 3 := by nlinarith
          have hdiff : (w - w ^ 3 / 6) - (min aR 1 - (min aR 1) ^ 3 / 6) =
              (w - min aR 1) * (1 - ((min aR 1) ^ 2 + min aR 1 * w + w ^ 2) / 6) := by ring
          nlinarith
        have hex_mono : 1 + aR ^ 2 / 2 + aR ^ 4 / 8 + aR ^ 6 / 48 ≤
            1 + y ^ 2 / 2 + y ^ 4 / 8 + y ^ 6 / 48 := by
          have h2 : aR ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ ha_nonneg hka 2
          have h4 : aR ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ ha_nonneg hka 4
          have h6 : aR ^ 6 ≤ y ^ 6 := pow_le_pow_left₀ ha_nonneg hka 6
          linarith
        set dR : ℝ := (dNat_u4 k.val : ℝ) / (dScale_u4 : ℝ)
        have hdS_pos : (0 : ℝ) < (dScale_u4 : ℝ) := by unfold dScale_u4; positivity
        have hdN_pos : (0 : ℝ) < (dNat_u4 k.val : ℝ) := by exact_mod_cast hgrid.1
        have hdR_pos : 0 < dR := div_pos hdN_pos hdS_pos
        have hd_cast : dR = (1 + aR ^ 2 / 2 + aR ^ 4 / 8 + aR ^ 6 / 48) *
            ((125 / 100 : ℝ) + min aR 1 - (min aR 1) ^ 3 / 6) := by
          have hmin_eq : ((min k.val 40 : ℕ) : ℝ) = 40 * min aR 1 := by
            dsimp [aR]
            by_cases hk40 : k.val ≤ 40
            · have hkR : (k.val : ℝ) ≤ 40 := by exact_mod_cast hk40
              rw [Nat.min_eq_left hk40, min_eq_left (by linarith)]
              ring
            · push Not at hk40
              have hkR : (40 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk40.le
              rw [Nat.min_eq_right hk40.le, min_eq_right (by linarith)]
              norm_num
          have hsub_le : 2 * (min k.val 40) ^ 3 ≤ 15 * 40 ^ 3 + 12 * 40 ^ 2 * min k.val 40 := by
            have hm : min k.val 40 ≤ 40 := Nat.min_le_right _ _
            have h3 : (min k.val 40) ^ 3 ≤ 40 ^ 3 := Nat.pow_le_pow_left hm 3
            omega
          dsimp [dR]
          rw [dNat_u4, dScale_u4, Nat.cast_mul, Nat.cast_sub hsub_le]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [hmin_eq]
          dsimp [aR]
          ring
        have hd_le_D : dR ≤ D := by
          rw [hd_cast]
          dsimp [D]
          have hphi_a_pos : 0 ≤ (125 / 100 : ℝ) + min aR 1 - (min aR 1) ^ 3 / 6 := by
            have ha2 : (min aR 1) ^ 2 ≤ 1 := by nlinarith
            have ha3 : (min aR 1) ^ 3 ≤ min aR 1 := by nlinarith
            linarith
          exact mul_le_mul hex_mono hphi_mono hphi_a_pos (by positivity)
        have hr_le_d : millsR y ≤ 1 / dR := by
          calc millsR y ≤ D⁻¹ := hr_le
            _ ≤ dR⁻¹ := inv_anti₀ hdR_pos hd_le_D
            _ = 1 / dR := (one_div _).symm
        have hfac_le : (y + millsR y) * (y + 2 * millsR y) - 1 ≤
            (bR + 1 / dR) * (bR + 2 / dR) - 1 := by
          have h1 : y + millsR y ≤ bR + 1 / dR := add_le_add hkb hr_le_d
          have h2 : y + 2 * millsR y ≤ bR + 2 / dR := by
            have : 2 * millsR y ≤ 2 / dR := by
              calc 2 * millsR y ≤ 2 * (1 / dR) := mul_le_mul_of_nonneg_left hr_le_d (by norm_num)
                _ = 2 / dR := by ring
            exact add_le_add hkb this
          have hpos1 : 0 ≤ y + 2 * millsR y := by linarith
          have hpos2 : 0 ≤ bR + 1 / dR := by linarith
          exact sub_le_sub_right (mul_le_mul h1 h2 hpos1 hpos2) 1
        have hstep : millsR y * ((y + millsR y) * (y + 2 * millsR y) - 1) ≤
            (1 / dR) * ((bR + 1 / dR) * (bR + 2 / dR) - 1) :=
          mul_le_mul hr_le_d hfac_le hpos_fac.le (by positivity)
        have hgrid_R : (1 / dR) * ((bR + 1 / dR) * (bR + 2 / dR) - 1) ≤ 35 / 100 := by
          apply grid_ineq_real_u4 hdN_pos hdS_pos
          have hnat : ((100 * dScale_u4 * ((k.val + 1) * dNat_u4 k.val + 40 * dScale_u4) *
              ((k.val + 1) * dNat_u4 k.val + 80 * dScale_u4) : ℕ) : ℝ) ≤
              ((35 * 1600 * dNat_u4 k.val ^ 3 + 100 * 1600 * dScale_u4 * dNat_u4 k.val ^ 2 : ℕ) : ℝ) :=
            Nat.cast_le.mpr hgrid.2
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hnat
        linarith
      · push Not at hy2
        have hw_eq : w = 1 := min_eq_right (by linarith)
        have hD_eq : D = (1 + y ^ 2 / 2 + y ^ 4 / 8 + y ^ 6 / 48) * (25 / 12 : ℝ) := by
          dsimp [D]; rw [hw_eq]; ring
        exact millsR_second_deriv_ge2_aux_u4 hy2 (millsR_pos_u4 (by linarith)).le hr_le hD_pos hD_eq hpos_fac.le

/-- Second-order Taylor upper bound for `millsR`: for all `z ≥ -1/50` and `d ≥ 0`,
`millsR (z + d) ≤ millsR z + millsR' z * d + (7 / 40) * d^2`. -/
private lemma millsR_taylor_le_u4 {z d : ℝ} (hz : -1 / 50 ≤ z) (hd : 0 ≤ d) :
    millsR (z + d) ≤ millsR z + (-millsR z * (z + millsR z)) * d + (7 / 40) * d ^ 2 := by
  let f : ℝ → ℝ := fun t => millsR t - (millsR z + (-millsR z * (z + millsR z)) * (t - z) + (7 / 40) * (t - z) ^ 2)
  let f' : ℝ → ℝ := fun t => (-millsR t * (t + millsR t)) - ((-millsR z * (z + millsR z)) + (7 / 20) * (t - z))
  have hf : ∀ t ∈ Set.Ici z, HasDerivAt f (f' t) t := fun t ht => by
    have ht1 : -1 ≤ t := by linarith [Set.mem_Ici.mp ht]
    have h1 := hasDerivAt_millsR_u4 ht1
    have ha : HasDerivAt (fun t : ℝ => t - z) 1 t := (hasDerivAt_id t).sub_const z
    have hb : HasDerivAt (fun t : ℝ => (t - z) ^ 2) (2 * (t - z)) t :=
      (ha.pow 2).congr_deriv (by ring)
    have hc1 : HasDerivAt (fun t : ℝ => millsR z + (-millsR z * (z + millsR z)) * (t - z))
        (-millsR z * (z + millsR z)) t :=
      ((ha.const_mul (-millsR z * (z + millsR z))).const_add (millsR z)).congr_deriv (by ring)
    have hc2 : HasDerivAt (fun t : ℝ => (7 / 40 : ℝ) * (t - z) ^ 2) ((7 / 20) * (t - z)) t :=
      (hb.const_mul (7 / 40 : ℝ)).congr_deriv (by ring)
    exact h1.fun_sub (hc1.fun_add hc2)
  have hf' : ∀ t ∈ Set.Ici z,
      HasDerivAt f' (millsR t * ((t + millsR t) * (t + 2 * millsR t) - 1) - 7 / 20) t := fun t ht => by
    have ht1 : -1 ≤ t := by linarith [Set.mem_Ici.mp ht]
    have h1 := hasDerivAt_millsR_deriv_u4 ht1
    have ha : HasDerivAt (fun t : ℝ => t - z) 1 t := (hasDerivAt_id t).sub_const z
    have h2 : HasDerivAt (fun t : ℝ => (-millsR z * (z + millsR z)) + (7 / 20) * (t - z)) (7 / 20) t :=
      ((ha.const_mul (7 / 20 : ℝ)).const_add (-millsR z * (z + millsR z))).congr_deriv (by ring)
    exact h1.fun_sub h2
  have hf'_anti : AntitoneOn f' (Set.Ici z) :=
    antitoneOn_of_deriv_nonpos (convex_Ici z)
      (fun t ht => (hf' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf' t (interior_subset ht)).deriv]
        have hty : -1 / 50 ≤ t := by linarith [Set.mem_Ici.mp (interior_subset ht)]
        linarith [millsR_second_deriv_le_u4 hty])
  have hf'_nonpos : ∀ t ∈ Set.Ici z, f' t ≤ 0 := fun t ht => by
    have := hf'_anti Set.self_mem_Ici ht ht
    simp only [f', sub_self, mul_zero, add_zero] at this
    exact this
  have hf_anti : AntitoneOn f (Set.Ici z) :=
    antitoneOn_of_deriv_nonpos (convex_Ici z)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf t (interior_subset ht)).deriv]
        exact hf'_nonpos t (interior_subset ht))
  have hzd : z + d ∈ Set.Ici z := by simp [hd]
  have hle := hf_anti Set.self_mem_Ici hzd (by linarith)
  simp only [f, add_sub_cancel_left, sub_self, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at hle
  linarith


private lemma Phi_mono_u4 {a b : ℝ} (hab : a ≤ b) : Phi a ≤ Phi b := by
  have hcont : Continuous gpdf := by unfold gpdf; fun_prop
  unfold Phi
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b)
  have hnn : 0 ≤ ∫ t in a..b, gpdf t :=
    intervalIntegral.integral_nonneg hab (fun t _ => (gpdf_pos_u4 t).le)
  linarith

private noncomputable def z0 : ℝ := -Real.sqrt 2 / 100
private noncomputable def z1 : ℝ := (239 / 100 : ℝ) * Real.sqrt 2

private lemma sqrt_two_bounds_u4 : (1414 / 1000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1415 / 1000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sqrt_pi_div_two_bounds_u4 :
    (12532 / 10000 : ℝ) < Real.sqrt (Real.pi / 2) ∧ Real.sqrt (Real.pi / 2) < 12534 / 10000 := by
  have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; linarith

private lemma sqrt_two_pi_lt_u4 : Real.sqrt (2 * Real.pi) < 25067 / 10000 := by
  have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  rw [Real.sqrt_lt' (by norm_num)]; linarith

private lemma z0_bounds_u4 : (-1415 / 100000 : ℝ) < z0 ∧ z0 < -1414 / 100000 := by
  have ⟨h1, h2⟩ := sqrt_two_bounds_u4
  dsimp [z0]; constructor <;> linarith

private lemma z0_ge_u4 : (-1 / 50 : ℝ) ≤ z0 := by linarith [z0_bounds_u4.1]

private lemma Phi_z0_bounds_u4 : (1239 / 1000 : ℝ) ≤ Phi z0 ∧ Phi z0 ≤ 1240 / 1000 := by
  have hz0_neg : z0 ≤ 0 := by linarith [z0_bounds_u4.2]
  have hcont : Continuous gpdf := by
    unfold gpdf; fun_prop
  have hint_eq : ∫ t in (0 : ℝ)..z0, gpdf t = -(∫ t in z0..0, gpdf t) :=
    intervalIntegral.integral_symm _ _
  have hint_le : ∫ t in z0..0, gpdf t ≤ -z0 := by
    have h1 : ∫ t in z0..0, gpdf t ≤ ∫ _ in z0..0, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hz0_neg (hcont.intervalIntegrable _ _)
        intervalIntegrable_const (fun t _ => gpdf_le_one_u4 t)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  have hint_ge : (-z0) * (1 - z0 ^ 2 / 2) ≤ ∫ t in z0..0, gpdf t := by
    have h1 : ∫ _ in z0..0, (1 - z0 ^ 2 / 2 : ℝ) ≤ ∫ t in z0..0, gpdf t :=
      intervalIntegral.integral_mono_on hz0_neg intervalIntegrable_const
        (hcont.intervalIntegrable _ _) (fun t ht => by
          have ht2 : t ^ 2 ≤ z0 ^ 2 := by nlinarith [ht.1, ht.2]
          have := Real.add_one_le_exp (-t ^ 2 / 2)
          unfold gpdf; linarith)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
  have hpi := sqrt_pi_div_two_bounds_u4
  have hz0 := z0_bounds_u4
  have hz0_sq : z0 ^ 2 ≤ (15 / 1000 : ℝ) ^ 2 := by nlinarith [hz0.1, hz0.2]
  unfold Phi
  rw [hint_eq]
  constructor <;> nlinarith

private lemma millsR_z0_bounds_u4 : (806 / 1000 : ℝ) ≤ millsR z0 ∧ millsR z0 ≤ 808 / 1000 := by
  have hphi := Phi_z0_bounds_u4
  have hphi_pos : 0 < Phi z0 := by linarith
  have hz0_sq : z0 ^ 2 = 2 / 10000 := by
    dsimp [z0]; rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]; norm_num
  have hg_le : gpdf z0 ≤ 1 := gpdf_le_one_u4 z0
  have hg_ge : (9999 / 10000 : ℝ) ≤ gpdf z0 := by
    unfold gpdf; rw [hz0_sq]; linarith [Real.add_one_le_exp (-(2 / 10000 : ℝ) / 2)]
  unfold millsR
  constructor
  · rw [le_div_iff₀ hphi_pos]; linarith
  · rw [div_le_iff₀ hphi_pos]; linarith

private lemma Phi_z1_le_u4 : Phi z1 ≤ 25067 / 10000 := by
  linarith [Phi_le_sqrt_two_pi_u4 z1, sqrt_two_pi_lt_u4]

private lemma millsR_z1_le_u4 : millsR z1 ≤ 1 / 100 := by
  have hz1_ge : (337 / 100 : ℝ) ≤ z1 := by
    dsimp [z1]; linarith [sqrt_two_bounds_u4.1]
  have hz1_pos : 0 ≤ z1 := by linarith
  have hphi_ge : (1 : ℝ) ≤ Phi z1 := by
    have h0 : Phi 0 ≤ Phi z1 := Phi_mono_u4 hz1_pos
    have hphi0 : Phi 0 = Real.sqrt (Real.pi / 2) := by simp [Phi]
    linarith [sqrt_pi_div_two_bounds_u4.1]
  have h5_le : (5 : ℝ) ≤ z1 ^ 2 / 2 := by nlinarith
  have hexp5 : (100 : ℝ) ≤ Real.exp (z1 ^ 2 / 2) := by
    have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : ((27 / 10 : ℝ) ^ 5) ≤ Real.exp 5 := by
      calc (27 / 10 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
        _ = Real.exp (5 * 1) := (Real.exp_nat_mul 1 5).symm
        _ = Real.exp 5 := by norm_num
    have hmono : Real.exp 5 ≤ Real.exp (z1 ^ 2 / 2) := Real.exp_le_exp.mpr h5_le
    norm_num at hpow
    linarith
  have hg_le : gpdf z1 ≤ 1 / 100 := by
    unfold gpdf
    rw [show -z1 ^ 2 / 2 = -(z1 ^ 2 / 2) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp5
  unfold millsR
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma millsR_antitoneOn_u4 : AntitoneOn millsR (Set.Ici (-1 / 50 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x hx => (hasDerivAt_millsR_u4 (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_millsR_u4 (by linarith [Set.mem_Ici.mp (interior_subset hx)])).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_)
  have hx' : (-1 / 50 : ℝ) ≤ x := Set.mem_Ici.mp (interior_subset hx)
  rw [(hasDerivAt_millsR_u4 (by linarith)).deriv]
  have hr_pos : 0 < millsR x := millsR_pos_u4 (by linarith)
  have hsum_pos : 0 ≤ x + millsR x := by
    by_cases h0 : 0 ≤ x
    · linarith
    · push Not at h0
      have hphi_le : Phi x ≤ Real.sqrt (Real.pi / 2) := by
        have := Phi_mono_u4 h0.le; simp only [Phi, intervalIntegral.integral_same, add_zero] at this; exact this
      have hphi_lt : Phi x < 13 / 10 := by linarith [sqrt_pi_div_two_bounds_u4.2]
      have hg_ge : (1 / 2 : ℝ) ≤ gpdf x := by
        unfold gpdf
        have hx2 : x ^ 2 ≤ 1 := by nlinarith
        linarith [Real.add_one_le_exp (-x ^ 2 / 2)]
      have hphi_pos : 0 < Phi x := Phi_pos_u4 (by linarith)
      have hr_ge : (1 / 5 : ℝ) ≤ millsR x := by
        unfold millsR; rw [le_div_iff₀ hphi_pos]; linarith
      linarith
  nlinarith


/- ### Section 2: Binomial distribution, Hoeffding bound, and Harris's inequality -/

private lemma exp_le_cubic_abs_u4 {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + |x| ^ 3 / 3 := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  have h1 := (abs_sub_le_iff.mp h).1
  have h3 : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
  linarith

private noncomputable def binomProb (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

private noncomputable def binomTail (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (k ≤ ·), binomProb n p j

private lemma binomProb_nonneg_u4 {n j : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomProb n p j := by
  unfold binomProb
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

private lemma binomProb_sum_eq_one_u4 (n : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1), binomProb n p j = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold binomProb
  ring

private lemma binom_telescoping_u4 (n : ℕ) (p : ℝ) (k : ℕ) :
    ∑ j ∈ (Finset.range (n + 1)).filter (k ≤ ·), ((j : ℝ) - n * p) * binomProb n p j =
      (k : ℝ) * (1 - p) * binomProb n p k := by
  let f : ℕ → ℝ := fun j => (j : ℝ) * (1 - p) * binomProb n p j
  have hstep : ∀ j ∈ Finset.range (n + 1),
      ((j : ℝ) - n * p) * binomProb n p j = f j - f (j + 1) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : ((j : ℝ) - n * p) * binomProb n p j =
        (j : ℝ) * (1 - p) * binomProb n p j - ((n - j : ℕ) : ℝ) * p * binomProb n p j := by
      rw [Nat.cast_sub hjn]; ring
    rw [h1]
    dsimp only [f]
    congr 1
    by_cases hlt : j < n
    · have hch : (n - j) * n.choose j = (j + 1) * n.choose (j + 1) := by
        have := Nat.choose_succ_right_eq n j
        linarith
      have hchR : ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) = ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) := by
        exact_mod_cast hch
      have hpow1 : p * p ^ j = p ^ (j + 1) := by rw [pow_succ, mul_comm]
      have hpow2 : (1 - p) ^ (n - j) = (1 - p) * (1 - p) ^ (n - (j + 1)) := by
        have hsub : n - j = (n - (j + 1)) + 1 := by omega
        rw [hsub, pow_succ, mul_comm]
      unfold binomProb
      calc ((n - j : ℕ) : ℝ) * p * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j))
          = (((n - j : ℕ) : ℝ) * (n.choose j : ℝ)) * (p * p ^ j) * (1 - p) ^ (n - j) := by ring
        _ = (((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ)) * p ^ (j + 1) * ((1 - p) * (1 - p) ^ (n - (j + 1))) := by
            rw [hchR, hpow1, hpow2]
        _ = ((j + 1 : ℕ) : ℝ) * (1 - p) * ((n.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1))) := by
            ring
    · have hjeq : j = n := by omega
      subst hjeq
      simp [binomProb]
  by_cases hkn : k ≤ n
  · have hfilt : (Finset.range (n + 1)).filter (k ≤ ·) = Finset.Ico k (n + 1) := by
      ext j; simp [Finset.mem_Ico]; omega
    rw [hfilt]
    have hsum : ∑ j ∈ Finset.Ico k (n + 1), ((j : ℝ) - n * p) * binomProb n p j =
        ∑ j ∈ Finset.Ico k (n + 1), (f j - f (j + 1)) :=
      Finset.sum_congr rfl fun j hj => hstep j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
    have htel : ∀ b, k ≤ b → ∑ j ∈ Finset.Ico k b, (f j - f (j + 1)) = f k - f b := by
      intro b hb
      induction b, hb using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [Finset.sum_Ico_succ_top hb, ih]
        ring
    rw [hsum, htel (n + 1) (by omega)]
    have hfn : f (n + 1) = 0 := by
      simp [f, binomProb]
    rw [hfn, sub_zero]
  · have hemp : (Finset.range (n + 1)).filter (k ≤ ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j hj; simp only [Finset.mem_range] at hj; omega
    rw [hemp, Finset.sum_empty]
    simp [binomProb, Nat.choose_eq_zero_of_lt (by omega : n < k)]

private lemma binom_lower_tail_le_u4 {n k : ℕ} {p lam : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 2) :
    ∑ j ∈ (Finset.range (n + 1)).filter (· < k), binomProb n p j ≤
      Real.exp (-lam * ((n : ℝ) * p - k) + n * (lam ^ 2 / 8 + lam ^ 3 / 12)) := by
  have h1 : Real.exp (lam * ((n : ℝ) * p - k)) *
      (∑ j ∈ (Finset.range (n + 1)).filter (· < k), binomProb n p j) ≤
      ∑ j ∈ Finset.range (n + 1), binomProb n p j * Real.exp (lam * ((n : ℝ) * p - j)) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ (Finset.range (n + 1)).filter (· < k),
            Real.exp (lam * ((n : ℝ) * p - k)) * binomProb n p j
        ≤ ∑ j ∈ (Finset.range (n + 1)).filter (· < k),
            binomProb n p j * Real.exp (lam * ((n : ℝ) * p - j)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hj).2.le
          have hexp : Real.exp (lam * ((n : ℝ) * p - k)) ≤ Real.exp (lam * ((n : ℝ) * p - j)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hexp (binomProb_nonneg_u4 hp0 hp1)
      _ ≤ ∑ j ∈ Finset.range (n + 1), binomProb n p j * Real.exp (lam * ((n : ℝ) * p - j)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => ?_
          exact mul_nonneg (binomProb_nonneg_u4 hp0 hp1) (Real.exp_pos _).le
  have hmgf : ∑ j ∈ Finset.range (n + 1), binomProb n p j * Real.exp (lam * ((n : ℝ) * p - j)) =
      (p * Real.exp (-lam * (1 - p)) + (1 - p) * Real.exp (lam * p)) ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    unfold binomProb
    have hexp_eq : Real.exp (lam * ((n : ℝ) * p - j)) =
        (Real.exp (-lam * (1 - p))) ^ j * (Real.exp (lam * p)) ^ (n - j) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      rw [Nat.cast_sub hjn]
      ring
    rw [hexp_eq, mul_pow, mul_pow]
    ring
  have hbase_le : p * Real.exp (-lam * (1 - p)) + (1 - p) * Real.exp (lam * p) ≤
      Real.exp (lam ^ 2 / 8 + lam ^ 3 / 12) := by
    have h1p : 0 ≤ 1 - p := by linarith
    have habs1 : |-lam * (1 - p)| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have habs2 : |lam * p| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have he1 := exp_le_cubic_abs_u4 habs1
    have he2 := exp_le_cubic_abs_u4 habs2
    have habs1_eq : |-lam * (1 - p)| = lam * (1 - p) := by
      rw [show -lam * (1 - p) = -(lam * (1 - p)) by ring, abs_neg, abs_of_nonneg (by nlinarith)]
    have habs2_eq : |lam * p| = lam * p := abs_of_nonneg (by nlinarith)
    rw [habs1_eq] at he1
    rw [habs2_eq] at he2
    have hcomb : p * Real.exp (-lam * (1 - p)) + (1 - p) * Real.exp (lam * p) ≤
        1 + lam ^ 2 * p * (1 - p) / 2 + lam ^ 3 * p * (1 - p) * ((1 - p) ^ 2 + p ^ 2) / 3 := by
      have hm1 := mul_le_mul_of_nonneg_left he1 hp0
      have hm2 := mul_le_mul_of_nonneg_left he2 h1p
      linarith
    have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hpq_nn : 0 ≤ p * (1 - p) := mul_nonneg hp0 h1p
    have hsq : (1 - p) ^ 2 + p ^ 2 ≤ 1 := by nlinarith
    have hpoly : 1 + lam ^ 2 * p * (1 - p) / 2 + lam ^ 3 * p * (1 - p) * ((1 - p) ^ 2 + p ^ 2) / 3 ≤
        1 + (lam ^ 2 / 8 + lam ^ 3 / 12) := by
      have h2t : lam ^ 2 * p * (1 - p) / 2 ≤ lam ^ 2 / 8 := by nlinarith [sq_nonneg lam]
      have h3t : lam ^ 3 * p * (1 - p) * ((1 - p) ^ 2 + p ^ 2) / 3 ≤ lam ^ 3 / 12 := by
        have hlam3 : 0 ≤ lam ^ 3 := pow_nonneg hlam0 3
        have hprod : p * (1 - p) * ((1 - p) ^ 2 + p ^ 2) ≤ 1 / 4 := by nlinarith
        nlinarith
      linarith
    have hexp := Real.add_one_le_exp (lam ^ 2 / 8 + lam ^ 3 / 12)
    linarith
  have hbase_nn : 0 ≤ p * Real.exp (-lam * (1 - p)) + (1 - p) * Real.exp (lam * p) := by
    have h1p : 0 ≤ 1 - p := by linarith
    positivity
  have hpow_le : (p * Real.exp (-lam * (1 - p)) + (1 - p) * Real.exp (lam * p)) ^ n ≤
      Real.exp (n * (lam ^ 2 / 8 + lam ^ 3 / 12)) := by
    calc (p * Real.exp (-lam * (1 - p)) + (1 - p) * Real.exp (lam * p)) ^ n
        ≤ (Real.exp (lam ^ 2 / 8 + lam ^ 3 / 12)) ^ n := pow_le_pow_left₀ hbase_nn hbase_le n
      _ = Real.exp (n * (lam ^ 2 / 8 + lam ^ 3 / 12)) := (Real.exp_nat_mul _ n).symm
  have hmul_le : Real.exp (lam * ((n : ℝ) * p - k)) *
      (∑ j ∈ (Finset.range (n + 1)).filter (· < k), binomProb n p j) ≤
      Real.exp (n * (lam ^ 2 / 8 + lam ^ 3 / 12)) := by
    linarith [h1, hmgf, hpow_le]
  have hfinal := mul_le_mul_of_nonneg_left hmul_le (Real.exp_pos (-lam * ((n : ℝ) * p - k))).le
  rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add] at hfinal
  have hzero : -lam * ((n : ℝ) * p - k) + lam * ((n : ℝ) * p - k) = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul] at hfinal
  exact hfinal

private lemma binomTail_ge_one_sub_u4 {n k : ℕ} {p lam : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 2) :
    1 - Real.exp (-lam * ((n : ℝ) * p - k) + n * (lam ^ 2 / 8 + lam ^ 3 / 12)) ≤
      binomTail n p k := by
  have hsplit : ∑ j ∈ Finset.range (n + 1), binomProb n p j =
      (∑ j ∈ (Finset.range (n + 1)).filter (· < k), binomProb n p j) +
      (∑ j ∈ (Finset.range (n + 1)).filter (k ≤ ·), binomProb n p j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (· < k)]
    congr 2; ext j; simp [not_lt]
  rw [binomProb_sum_eq_one_u4] at hsplit
  unfold binomTail
  linarith [binom_lower_tail_le_u4 (n := n) (k := k) hp0 hp1 hlam0 hlam1]

/- ### Part 2B: Bernoulli product measure & Harris's inequality -/

private def bernWeight_u4 {α : Type*} [Fintype α] (p : ℝ) (x : α → Bool) : ℝ :=
  ∏ i : α, if x i then p else 1 - p

private lemma bernWeight_nonneg_u4 {α : Type*} [Fintype α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : α → Bool) : 0 ≤ bernWeight_u4 p x := by
  unfold bernWeight_u4
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs <;> linarith

private lemma sum_bernWeight_eq_one_u4 {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ x : α → Bool, bernWeight_u4 p x = 1 := by
  unfold bernWeight_u4
  rw [← Fintype.prod_sum (fun (_ : α) (b : Bool) => if b then p else 1 - p)]
  simp

private def IsIncreasing_u4 {α : Type*} (f : (α → Bool) → ℝ) : Prop :=
  ∀ x y : α → Bool, (∀ i, x i ≤ y i) → f x ≤ f y

private lemma harris_fin_u4 : ∀ (n : ℕ) {p : ℝ}, 0 ≤ p → p ≤ 1 →
    ∀ (f g : (Fin n → Bool) → ℝ), IsIncreasing_u4 f → IsIncreasing_u4 g →
      (∑ x, bernWeight_u4 p x * f x) * (∑ x, bernWeight_u4 p x * g x) ≤
        ∑ x, bernWeight_u4 p x * (f x * g x)
  | 0, p, _, _, f, g, _, _ => by
    simp [bernWeight_u4]
  | n + 1, p, hp0, hp1, f, g, hf, hg => by
    have hsplit : ∀ h : (Fin (n + 1) → Bool) → ℝ,
        ∑ x, bernWeight_u4 p x * h x =
          p * (∑ y : Fin n → Bool, bernWeight_u4 p y * h (Fin.cons true y)) +
          (1 - p) * (∑ y : Fin n → Bool, bernWeight_u4 p y * h (Fin.cons false y)) := by
      intro h
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Finset.mul_sum]
      have hbw : ∀ (b : Bool) (y : Fin n → Bool),
          bernWeight_u4 p (Fin.cons b y) = (if b then p else 1 - p) * bernWeight_u4 p y := by
        intro b y; unfold bernWeight_u4; rw [Fin.prod_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, hbw, Bool.false_eq_true, ite_true, ite_false, mul_assoc]
    let F : Bool → ℝ := fun b => ∑ y : Fin n → Bool, bernWeight_u4 p y * f (Fin.cons b y)
    let G : Bool → ℝ := fun b => ∑ y : Fin n → Bool, bernWeight_u4 p y * g (Fin.cons b y)
    let H : Bool → ℝ := fun b => ∑ y : Fin n → Bool, bernWeight_u4 p y * (f (Fin.cons b y) * g (Fin.cons b y))
    have hinc_f : ∀ b, IsIncreasing_u4 (fun y => f (Fin.cons b y)) := fun b x y hxy =>
      hf _ _ fun i => Fin.cases (le_refl b) hxy i
    have hinc_g : ∀ b, IsIncreasing_u4 (fun y => g (Fin.cons b y)) := fun b x y hxy =>
      hg _ _ fun i => Fin.cases (le_refl b) hxy i
    have hIH : ∀ b, F b * G b ≤ H b := fun b =>
      harris_fin_u4 n hp0 hp1 _ _ (hinc_f b) (hinc_g b)
    have hF_le : F false ≤ F true := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hf _ _ fun i => Fin.cases (by simp) (fun _ => le_refl _) i)
        (bernWeight_nonneg_u4 hp0 hp1 y)
    have hG_le : G false ≤ G true := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hg _ _ fun i => Fin.cases (by simp) (fun _ => le_refl _) i)
        (bernWeight_nonneg_u4 hp0 hp1 y)
    rw [hsplit f, hsplit g, hsplit (fun x => f x * g x)]
    change (p * F true + (1 - p) * F false) * (p * G true + (1 - p) * G false) ≤
      p * H true + (1 - p) * H false
    have h1 : p * (F true * G true) + (1 - p) * (F false * G false) ≤
        p * H true + (1 - p) * H false :=
      add_le_add (mul_le_mul_of_nonneg_left (hIH true) hp0)
        (mul_le_mul_of_nonneg_left (hIH false) (by linarith))
    have h2 : (p * (F true * G true) + (1 - p) * (F false * G false)) -
        (p * F true + (1 - p) * F false) * (p * G true + (1 - p) * G false) =
        p * (1 - p) * (F true - F false) * (G true - G false) := by ring
    have h3 : 0 ≤ p * (1 - p) * (F true - F false) * (G true - G false) := by
      have h1p : 0 ≤ 1 - p := by linarith
      have hFt : 0 ≤ F true - F false := by linarith
      have hGt : 0 ≤ G true - G false := by linarith
      positivity
    linarith

private lemma harris_ineq_u4 {α : Type*} [Fintype α] [DecidableEq α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : (α → Bool) → ℝ} (hf : IsIncreasing_u4 f) (hg : IsIncreasing_u4 g) :
    (∑ x, bernWeight_u4 p x * f x) * (∑ x, bernWeight_u4 p x * g x) ≤
      ∑ x, bernWeight_u4 p x * (f x * g x) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eFun : (Fin (Fintype.card α) → Bool) ≃ (α → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have hbw : ∀ y : Fin (Fintype.card α) → Bool, bernWeight_u4 p (eFun y) = bernWeight_u4 p y := by
    intro y; unfold bernWeight_u4
    exact Fintype.prod_equiv e _ _ (fun i => by simp [eFun])
  have hsum : ∀ h : (α → Bool) → ℝ,
      ∑ x, bernWeight_u4 p x * h x = ∑ y, bernWeight_u4 p y * h (eFun y) := fun h => by
    rw [← eFun.sum_comp]
    refine Finset.sum_congr rfl fun y _ => by rw [hbw]
  rw [hsum f, hsum g, hsum (fun x => f x * g x)]
  refine harris_fin_u4 (Fintype.card α) hp0 hp1 (f ∘ eFun) (g ∘ eFun) ?_ ?_
  · intro x y hxy; exact hf _ _ fun i => hxy (e i)
  · intro x y hxy; exact hg _ _ fun i => hxy (e i)

private lemma harris_finset_prod_u4 {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : ι → (α → Bool) → Prop) [∀ i, DecidablePred (E i)]
    (hE : ∀ i, ∀ x y : α → Bool, (∀ a, x a ≤ y a) → E i x → E i y)
    (s : Finset ι) :
    ∏ i ∈ s, (∑ x : α → Bool, if E i x then bernWeight_u4 p x else 0) ≤
      ∑ x : α → Bool, if (∀ i ∈ s, E i x) then bernWeight_u4 p x else 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [sum_bernWeight_eq_one_u4]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hnn_a : 0 ≤ ∑ x : α → Bool, if E a x then bernWeight_u4 p x else 0 :=
      Finset.sum_nonneg fun x _ => by split_ifs <;> [exact bernWeight_nonneg_u4 hp0 hp1 x; exact le_refl 0]
    let fa : (α → Bool) → ℝ := fun x => if E a x then 1 else 0
    let fs : (α → Bool) → ℝ := fun x => if (∀ i ∈ s, E i x) then 1 else 0
    have hfa_inc : IsIncreasing_u4 fa := fun x y hxy => by
      dsimp only [fa]; split_ifs with h1 h2
      · exact le_refl 1
      · exact absurd (hE a x y hxy h1) h2
      · norm_num
      · exact le_refl 0
    have hfs_inc : IsIncreasing_u4 fs := fun x y hxy => by
      dsimp only [fs]; split_ifs with h1 h2
      · exact le_refl 1
      · exact absurd (fun i hi => hE i x y hxy (h1 i hi)) h2
      · norm_num
      · exact le_refl 0
    have hhar := harris_ineq_u4 hp0 hp1 hfa_inc hfs_inc
    have hrew1 : ∑ x, bernWeight_u4 p x * fa x = ∑ x, if E a x then bernWeight_u4 p x else 0 :=
      Finset.sum_congr rfl fun x _ => by dsimp only [fa]; split_ifs <;> ring
    have hrew2 : ∑ x, bernWeight_u4 p x * fs x = ∑ x, if (∀ i ∈ s, E i x) then bernWeight_u4 p x else 0 :=
      Finset.sum_congr rfl fun x _ => by dsimp only [fs]; split_ifs <;> ring
    have hrew3 : ∑ x, bernWeight_u4 p x * (fa x * fs x) =
        ∑ x, if (∀ i ∈ insert a s, E i x) then bernWeight_u4 p x else 0 :=
      Finset.sum_congr rfl fun x _ => by
        dsimp only [fa, fs]
        by_cases h1 : E a x <;> by_cases h2 : ∀ i ∈ s, E i x <;> simp [h1, h2]
    rw [hrew1, hrew2, hrew3] at hhar
    calc (∑ x, if E a x then bernWeight_u4 p x else 0) *
            ∏ i ∈ s, (∑ x, if E i x then bernWeight_u4 p x else 0)
        ≤ (∑ x, if E a x then bernWeight_u4 p x else 0) *
            (∑ x, if (∀ i ∈ s, E i x) then bernWeight_u4 p x else 0) :=
          mul_le_mul_of_nonneg_left ih hnn_a
      _ ≤ ∑ x, if (∀ i ∈ insert a s, E i x) then bernWeight_u4 p x else 0 := hhar

private lemma bernWeight_card_prob_u4 {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (s : Finset α) (j : ℕ) :
    (∑ x : α → Bool, if (s.filter (fun i => x i = true)).card = j then bernWeight_u4 p x else 0) =
      binomProb s.card p j := by
  classical
  let e : (α → Bool) ≃ ((i : {a // a ∈ s}) → Bool) × ((i : {a // a ∉ s}) → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun fg a => if h : a ∈ s then fg.1 ⟨a, h⟩ else fg.2 ⟨a, h⟩
      left_inv := fun x => by ext a; by_cases h : a ∈ s <;> simp [h]
      right_inv := fun ⟨f, g⟩ => by
        ext ⟨a, ha⟩ <;> simp [ha] }
  have hbw : ∀ x : α → Bool,
      bernWeight_u4 p x = bernWeight_u4 p (e x).1 * bernWeight_u4 p (e x).2 := by
    intro x; unfold bernWeight_u4
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ s)]
    congr 1 ; (convert rfl; exact rfl)
  have hcard : ∀ x : α → Bool,
      (s.filter (fun i => x i = true)).card =
        (Finset.univ.filter (fun i : {a // a ∈ s} => (e x).1 i = true)).card := by
    intro x
    refine Finset.card_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
    · intro a ha; simp [(Finset.mem_filter.mp ha).2, e]
    · intro a1 _ a2 _ h; exact congrArg Subtype.val h
    · intro ⟨a, ha⟩ h; exact ⟨a, Finset.mem_filter.mpr ⟨ha, (Finset.mem_filter.mp h).2⟩, rfl⟩
  have hsum : (∑ x : α → Bool, if (s.filter (fun i => x i = true)).card = j then bernWeight_u4 p x else 0) =
      ∑ fg : ((i : {a // a ∈ s}) → Bool) × ((i : {a // a ∉ s}) → Bool),
        if (Finset.univ.filter (fun i : {a // a ∈ s} => fg.1 i = true)).card = j then
          bernWeight_u4 p fg.1 * bernWeight_u4 p fg.2
        else 0 := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => by rw [hbw x, hcard x]
  rw [hsum, Fintype.sum_prod_type]
  have hinner : ∀ f : {a // a ∈ s} → Bool,
      (∑ g : {a // a ∉ s} → Bool,
        if (Finset.univ.filter (fun i => f i = true)).card = j then
          bernWeight_u4 p f * bernWeight_u4 p g
        else 0) =
      if (Finset.univ.filter (fun i => f i = true)).card = j then bernWeight_u4 p f else 0 := by
    intro f
    split_ifs
    · rw [← Finset.mul_sum, sum_bernWeight_eq_one_u4, mul_one]
    · simp
  simp_rw [hinner]
  have hval : ∀ f : {a // a ∈ s} → Bool,
      (Finset.univ.filter (fun i => f i = true)).card = j →
      bernWeight_u4 p f = p ^ j * (1 - p) ^ (s.card - j) := by
    intro f hf
    unfold bernWeight_u4
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => f i = true)]
    have hp1 : ∏ i ∈ Finset.univ.filter (fun i => f i = true), (if f i then p else 1 - p) = p ^ j := by
      have : ∀ i ∈ Finset.univ.filter (fun i => f i = true), (if f i then p else 1 - p) = p := by
        intro i hi; simp [(Finset.mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl this, Finset.prod_const, hf]
    have hp2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ f i = true), (if f i then p else 1 - p) =
        (1 - p) ^ (s.card - j) := by
      have : ∀ i ∈ Finset.univ.filter (fun i => ¬ f i = true), (if f i then p else 1 - p) = 1 - p := by
        intro i hi; have hfi : f i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2; simp [hfi]
      rw [Finset.prod_congr rfl this, Finset.prod_const]
      congr 1
      have htot := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun i : {a // a ∈ s} => f i = true) (f := fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe] at htot
      omega
    rw [hp1, hp2]
  rw [← Finset.sum_filter]
  have hconst : ∑ f ∈ Finset.univ.filter (fun f : {a // a ∈ s} → Bool =>
        (Finset.univ.filter (fun i => f i = true)).card = j), bernWeight_u4 p f =
      ∑ _ ∈ Finset.univ.filter (fun f : {a // a ∈ s} → Bool =>
        (Finset.univ.filter (fun i => f i = true)).card = j), (p ^ j * (1 - p) ^ (s.card - j)) :=
    Finset.sum_congr rfl fun f hf => hval f (Finset.mem_filter.mp hf).2
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hcnt : (Finset.univ.filter (fun f : {a // a ∈ s} → Bool =>
      (Finset.univ.filter (fun i => f i = true)).card = j)).card = s.card.choose j := by
    have hbij : (Finset.univ.filter (fun f : {a // a ∈ s} → Bool =>
        (Finset.univ.filter (fun i => f i = true)).card = j)).card =
        (Finset.powersetCard j (Finset.univ : Finset {a // a ∈ s})).card := by
      refine Finset.card_bij (fun f _ => Finset.univ.filter (fun i => f i = true)) ?_ ?_ ?_
      · intro f hf
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
      · intro f1 _ f2 _ h
        ext i
        have hi : i ∈ Finset.univ.filter (fun i => f1 i = true) ↔
            i ∈ Finset.univ.filter (fun i => f2 i = true) := by rw [h]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : f1 i <;> cases h2 : f2 i <;> simp_all
      · intro A hA
        refine ⟨fun i => decide (i ∈ A), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          convert (Finset.mem_powersetCard.mp hA).2
          ext i; simp
        · ext i; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
  rw [hcnt]
  unfold binomProb
  ring

private lemma bernWeight_tail_prob_u4 {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (s : Finset α) (k : ℕ) :
    (∑ x : α → Bool, if k ≤ (s.filter (fun i => x i = true)).card then bernWeight_u4 p x else 0) =
      binomTail s.card p k := by
  unfold binomTail
  simp_rw [← bernWeight_card_prob_u4 p s]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hle : (s.filter (fun i => x i = true)).card ≤ s.card := Finset.card_filter_le _ _
  by_cases hk : k ≤ (s.filter (fun i => x i = true)).card
  · rw [if_pos hk]
    rw [Finset.sum_ite_eq]
    rw [if_pos]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hk⟩
  · rw [if_neg hk]
    rw [Finset.sum_ite_eq]
    rw [if_neg]
    simp [hk]


/- ### Section 3: Uniform inverse-Mills ratio bound for binomial tails -/

private lemma one_add_ge_exp_sub_sq_u4 {u : ℝ} (hu : |u| ≤ 1 / 4) :
    Real.exp (u - u ^ 2) ≤ 1 + u := by
  have hu1 : -(1 / 4 : ℝ) ≤ u := (abs_le.mp hu).1
  have hu2 : u ≤ 1 / 4 := (abs_le.mp hu).2
  have h1 : |u - u ^ 2| ≤ 5 / 16 := by
    rw [abs_le]; constructor <;> nlinarith
  have h2 := exp_le_cubic_abs_u4 (by linarith : |u - u ^ 2| ≤ 1)
  have h3 : |u - u ^ 2| ^ 3 ≤ (5 / 16 : ℝ) * (u - u ^ 2) ^ 2 := by
    have hsq : |u - u ^ 2| ^ 2 = (u - u ^ 2) ^ 2 := sq_abs _
    calc |u - u ^ 2| ^ 3 = |u - u ^ 2| * |u - u ^ 2| ^ 2 := by ring
      _ ≤ (5 / 16) * |u - u ^ 2| ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (5 / 16) * (u - u ^ 2) ^ 2 := by rw [hsq]
  have h4 : (u - u ^ 2) ^ 2 ≤ (25 / 16 : ℝ) * u ^ 2 := by
    have : (1 - u) ^ 2 ≤ 25 / 16 := by nlinarith
    have heq : (u - u ^ 2) ^ 2 = u ^ 2 * (1 - u) ^ 2 := by ring
    nlinarith [sq_nonneg u]
  nlinarith

private lemma Phi_neg_five_le_u4 : Phi (-5) ≤ 1 / 10000 := by
  have hint_full : ∫ x in Set.Ioi (0 : ℝ), gpdf x = Real.sqrt (Real.pi / 2) := by
    have h := integral_gaussian_Ioi (1 / 2 : ℝ)
    have h1 : (∫ x in Set.Ioi (0 : ℝ), gpdf x) =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      unfold gpdf; congr 1; ring
    rw [h1, h, show Real.pi / (1 / 2 : ℝ) = 4 * (Real.pi / 2) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    ring
  have h_integrable_full : IntegrableOn gpdf (Set.Ioi (0 : ℝ)) volume := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn (s := Set.Ioi (0 : ℝ))
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    unfold gpdf; simp only [neg_mul, one_div]; ring_nf
  have h_split : ∫ x in Set.Ioi (0 : ℝ), gpdf x =
      (∫ x in Set.Ioc (0 : ℝ) 5, gpdf x) + ∫ x in Set.Ioi (5 : ℝ), gpdf x := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (h_integrable_full.mono_set Set.Ioc_subset_Ioi_self)
      (h_integrable_full.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 5)))]
    congr 2; ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
    · intro hx; by_cases h5 : x ≤ 5
      · exact Or.inl ⟨hx, h5⟩
      · exact Or.inr (lt_of_not_ge h5)
    · rintro (⟨hx, _⟩ | hx) <;> linarith
  have h_symm : ∫ t in (0 : ℝ)..(-5 : ℝ), gpdf t = -(∫ x in Set.Ioc (0 : ℝ) 5, gpdf x) := by
    rw [intervalIntegral.integral_symm]
    have h_even : ∫ t in (-5 : ℝ)..0, gpdf t = ∫ t in (0 : ℝ)..5, gpdf t := by
      have h1 : ∫ t in (-5 : ℝ)..0, gpdf t = ∫ t in (-5 : ℝ)..0, gpdf (-t) := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        unfold gpdf; congr 1; ring
      rw [h1, intervalIntegral.integral_comp_neg, neg_zero, neg_neg]
    rw [h_even, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 5)]
  have hPhi_eq : Phi (-5) = ∫ x in Set.Ioi (5 : ℝ), gpdf x := by
    unfold Phi; rw [h_symm, ← hint_full, h_split]; ring
  rw [hPhi_eq]
  have hderiv5 : ∀ x ∈ Set.Ioi (5 : ℝ),
      HasDerivAt (fun t : ℝ => -gpdf t / 5) ((x / 5) * gpdf x) x := fun x _ => by
    unfold gpdf
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
      simpa [mul_comm] using (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by ring)
    exact ((h1.exp.neg).div_const 5).congr_deriv (by ring)
  have hcont5 : ContinuousWithinAt (fun t : ℝ => -gpdf t / 5) (Set.Ici 5) 5 := by
    have : Continuous (fun t : ℝ => -gpdf t / 5) := by unfold gpdf; fun_prop
    exact this.continuousWithinAt
  have htend5 : Tendsto (fun t : ℝ => -gpdf t / 5) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 2)) atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hfun : (fun t : ℝ => -t ^ 2 / 2) = fun t => -(t ^ 2 / 2) := by ext t; ring
      rw [hfun]
      exact tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num))
    simpa [gpdf] using (h1.neg).div_const 5
  have hnonneg5 : ∀ x ∈ Set.Ioi (5 : ℝ), 0 ≤ (x / 5) * gpdf x := fun x hx => by
    unfold gpdf
    have hx0 : (0 : ℝ) ≤ x := by linarith [Set.mem_Ioi.mp hx]
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have h_dom : ∫ x in Set.Ioi (5 : ℝ), gpdf x ≤ ∫ x in Set.Ioi (5 : ℝ), (x / 5) * gpdf x := by
    have h_int_dom : IntegrableOn (fun x => (x / 5) * gpdf x) (Set.Ioi (5 : ℝ)) volume :=
      integrableOn_Ioi_deriv_of_nonneg hcont5 hderiv5 hnonneg5 htend5
    refine setIntegral_mono_on
      (h_integrable_full.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 5)))
      h_int_dom measurableSet_Ioi fun x hx => ?_
    have hx5 : (5 : ℝ) ≤ x := (Set.mem_Ioi.mp hx).le
    have hg : 0 ≤ gpdf x := (Real.exp_pos _).le
    have h1 : (1 : ℝ) ≤ x / 5 := by linarith
    nlinarith
  have h_eval : ∫ x in Set.Ioi (5 : ℝ), (x / 5) * gpdf x = gpdf 5 / 5 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg hcont5 hderiv5 hnonneg5 htend5
    linarith
  have hg5 : gpdf 5 / 5 ≤ 1 / 10000 := by
    unfold gpdf
    have hexp12 : (2000 : ℝ) ≤ Real.exp (25 / 2 : ℝ) := by
      have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : ((27 / 10 : ℝ) ^ 12) ≤ Real.exp 12 := by
        calc (27 / 10 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) h1 12
          _ = Real.exp (12 * 1) := (Real.exp_nat_mul 1 12).symm
          _ = Real.exp 12 := by norm_num
      have hmono : Real.exp 12 ≤ Real.exp (25 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      norm_num at hpow
      linarith
    rw [show -(5 : ℝ) ^ 2 / 2 = -(25 / 2 : ℝ) by norm_num, Real.exp_neg, inv_eq_one_div]
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

private lemma binom_ratio_monotone_bound_u4 {n k : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hk : k ≤ Nat.floor ((n : ℝ) * p)) :
    binomProb n p k / binomTail n p k ≤ 1 / ((Nat.floor ((n : ℝ) * p) - k + 1 : ℕ) : ℝ) := by
  set M := Nat.floor ((n : ℝ) * p)
  have hM_le_n : M ≤ n := by
    have h1 : (M : ℝ) ≤ (n : ℝ) * p := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) * p ≤ (n : ℝ) := by nlinarith
    exact_mod_cast le_trans h1 h2
  have hstep : ∀ j, j < M → binomProb n p j ≤ binomProb n p (j + 1) := by
    intro j hj
    have hjn : j < n := lt_of_lt_of_le hj hM_le_n
    have hch : (n - j) * n.choose j = (j + 1) * n.choose (j + 1) := by
      have := Nat.choose_succ_right_eq n j; linarith
    have hchR : ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) = ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) := by
      exact_mod_cast hch
    have hj1_le : (j + 1 : ℝ) ≤ (n : ℝ) * p := by
      have : j + 1 ≤ M := hj
      have hM : (M : ℝ) ≤ (n : ℝ) * p := Nat.floor_le (by positivity)
      exact le_trans (by exact_mod_cast this) hM
    have hineq : (j + 1 : ℝ) * (1 - p) ≤ ((n - j : ℕ) : ℝ) * p := by
      rw [Nat.cast_sub hjn.le]; nlinarith
    have hmul : (j + 1 : ℝ) * (1 - p) * binomProb n p (j + 1) =
        ((n - j : ℕ) : ℝ) * p * binomProb n p j := by
      have hpow1 : p * p ^ j = p ^ (j + 1) := by rw [pow_succ, mul_comm]
      have hpow2 : (1 - p) ^ (n - j) = (1 - p) * (1 - p) ^ (n - (j + 1)) := by
        have hsub : n - j = (n - (j + 1)) + 1 := by omega
        rw [hsub, pow_succ, mul_comm]
      unfold binomProb
      calc (j + 1 : ℝ) * (1 - p) * ((n.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1)))
          = (((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ)) * p ^ (j + 1) * ((1 - p) * (1 - p) ^ (n - (j + 1))) := by
            push_cast; ring
        _ = (((n - j : ℕ) : ℝ) * (n.choose j : ℝ)) * (p * p ^ j) * (1 - p) ^ (n - j) := by
            rw [← hchR, ← hpow1, ← hpow2]
        _ = ((n - j : ℕ) : ℝ) * p * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by ring
    have hpos : 0 < (j + 1 : ℝ) * (1 - p) := by
      have : 0 < 1 - p := by linarith
      positivity
    have hbp_nn : 0 ≤ binomProb n p j := by
      unfold binomProb; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)) (pow_nonneg (by linarith) _)
    have : (j + 1 : ℝ) * (1 - p) * binomProb n p j ≤ (j + 1 : ℝ) * (1 - p) * binomProb n p (j + 1) := by
      rw [hmul]; exact mul_le_mul_of_nonneg_right hineq hbp_nn
    exact le_of_mul_le_mul_left this hpos
  have hmono : ∀ j, k ≤ j → j ≤ M → binomProb n p k ≤ binomProb n p j := by
    intro j hkj hjM
    induction j, hkj using Nat.le_induction with
    | base => exact le_refl _
    | succ j hkj ih =>
      exact le_trans (ih (by omega)) (hstep j (by omega))
  have hsub : Finset.Icc k M ⊆ (Finset.range (n + 1)).filter (k ≤ ·) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj.1⟩
  have htail_ge : ((M - k + 1 : ℕ) : ℝ) * binomProb n p k ≤ binomTail n p k := by
    unfold binomTail
    calc ((M - k + 1 : ℕ) : ℝ) * binomProb n p k
        = ∑ _ ∈ Finset.Icc k M, binomProb n p k := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hnat : M + 1 - k = M - k + 1 := by omega
          rw [hnat]
      _ ≤ ∑ j ∈ Finset.Icc k M, binomProb n p j :=
          Finset.sum_le_sum fun j hj => hmono j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
      _ ≤ ∑ j ∈ (Finset.range (n + 1)).filter (k ≤ ·), binomProb n p j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by
            unfold binomProb; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)) (pow_nonneg (by linarith) _)
  have hbp_pos : 0 < binomProb n p k := by
    unfold binomProb
    have hch : 0 < n.choose k := Nat.choose_pos (le_trans hk hM_le_n)
    have : 0 < 1 - p := by linarith
    positivity
  have hcnt_pos : (0 : ℝ) < ((M - k + 1 : ℕ) : ℝ) := by positivity
  have htail_pos : 0 < binomTail n p k := lt_of_lt_of_le (mul_pos hcnt_pos hbp_pos) htail_ge
  rw [div_le_div_iff₀ htail_pos hcnt_pos, one_mul, mul_comm]
  exact htail_ge

set_option maxHeartbeats 800000 in
/-- Uniform upper bound on `√(m/2) * binomProb n p k / binomTail n p k` against `millsR z'`. -/
private lemma binom_ratio_millsR_bound_u4 :
    ∀ᶠ m : ℕ in atTop, ∀ (n k : ℕ) (p : ℝ),
      |(n : ℝ) - 2 * m| ≤ 40 * Real.sqrt m →
      |(k : ℝ) - m| ≤ 40 * Real.sqrt m →
      (1 / 2 : ℝ) ≤ p → p ≤ 1 / 2 + 2 / Real.sqrt m →
      let z' := ((n : ℝ) * p - k) / Real.sqrt ((m : ℝ) / 2)
      (-1 / 50 : ℝ) ≤ z' → z' ≤ 26 →
      Real.sqrt ((m : ℝ) / 2) * (binomProb n p k / binomTail n p k) ≤ millsR z' + 3 / 10000 := by
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 24 : ℕ)] with m hm
  intro n k p hn hk hp0 hp1 z' hz'_lo hz'_hi
  have hmR : (10 ^ 24 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsm : (10 ^ 12 : ℝ) ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hsm_pos : 0 < Real.sqrt m := by linarith
  set s := Real.sqrt ((m : ℝ) / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = (m : ℝ) / 2 := Real.sq_sqrt (by linarith)
  have hs_ge : (7 * 10 ^ 5 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hs_le : s ≤ Real.sqrt m := Real.sqrt_le_sqrt (by linarith)
  set h := 1 / s
  have hh_pos : 0 < h := by positivity
  have hh_le : h ≤ 1 / (7 * 10 ^ 5 : ℝ) := by
    dsimp [h]; exact one_div_le_one_div_of_le (by norm_num) hs_ge
  set L : ℕ := Nat.floor (32 * s)
  have hL_le_R : (L : ℝ) ≤ 32 * s := Nat.floor_le (by positivity)
  have hL_ge_R : 32 * s - 1 ≤ (L : ℝ) := by linarith [Nat.lt_floor_add_one (32 * s)]
  have hLh_ge : (31 : ℝ) ≤ (L : ℝ) * h := by
    have : (L : ℝ) * h = (L : ℝ) / s := by dsimp [h]; ring
    rw [this, le_div_iff₀ hs_pos]; linarith
  have hknL : k + L ≤ n := by
    have hn_lo : 2 * (m : ℝ) - 40 * Real.sqrt m ≤ (n : ℝ) := by linarith [(abs_le.mp hn).1]
    have hk_hi : (k : ℝ) ≤ (m : ℝ) + 40 * Real.sqrt m := by linarith [(abs_le.mp hk).2]
    have : (k : ℝ) + (L : ℝ) ≤ (n : ℝ) := by nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ m by linarith)]
    exact_mod_cast this
  have hp_lt1 : p < 1 := by
    have : 2 / Real.sqrt m ≤ 1 / 100 := by rw [div_le_iff₀ hsm_pos]; linarith
    linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hbp_pos : 0 < binomProb n p k := by
    unfold binomProb
    have hch : 0 < n.choose k := Nat.choose_pos (by omega)
    positivity
  -- Step 1: Lower bound on B(n, p, k + i) / B(n, p, k) for 0 ≤ i ≤ L
  have hratio_step : ∀ r : ℕ, r < L →
      Real.exp (((n : ℝ) * p - k - (r + 1)) / ((m : ℝ) / 2) - 50000 / (m : ℝ)) ≤
        binomProb n p (k + r + 1) / binomProb n p (k + r) := by
    intro r hr
    have hkr_lt : k + r < n := by omega
    have hch : (n - (k + r)) * n.choose (k + r) = (k + r + 1) * n.choose (k + r + 1) := by
      have := Nat.choose_succ_right_eq n (k + r); linarith
    have hchR : ((n - (k + r) : ℕ) : ℝ) * (n.choose (k + r) : ℝ) =
        ((k + r + 1 : ℕ) : ℝ) * (n.choose (k + r + 1) : ℝ) := by exact_mod_cast hch
    have hbp_kr_pos : 0 < binomProb n p (k + r) := by
      unfold binomProb
      have hcp : 0 < n.choose (k + r) := Nat.choose_pos (by omega)
      positivity
    have hreq : binomProb n p (k + r + 1) / binomProb n p (k + r) =
        ((n - (k + r) : ℕ) : ℝ) * p / (((k + r + 1 : ℕ) : ℝ) * (1 - p)) := by
      rw [div_eq_div_iff hbp_kr_pos.ne' (by positivity)]
      have hpow1 : p ^ (k + r + 1) = p * p ^ (k + r) := by rw [pow_succ, mul_comm]
      have hpow2 : (1 - p) ^ (n - (k + r)) = (1 - p) * (1 - p) ^ (n - (k + r + 1)) := by
        have hsub : n - (k + r) = (n - (k + r + 1)) + 1 := by omega
        rw [hsub, pow_succ, mul_comm]
      unfold binomProb
      calc ((n.choose (k + r + 1) : ℝ) * p ^ (k + r + 1) * (1 - p) ^ (n - (k + r + 1))) *
              (((k + r + 1 : ℕ) : ℝ) * (1 - p))
          = (((k + r + 1 : ℕ) : ℝ) * (n.choose (k + r + 1) : ℝ)) * p ^ (k + r + 1) *
              ((1 - p) * (1 - p) ^ (n - (k + r + 1))) := by ring
        _ = (((n - (k + r) : ℕ) : ℝ) * (n.choose (k + r) : ℝ)) * (p * p ^ (k + r)) *
              (1 - p) ^ (n - (k + r)) := by rw [← hchR, ← hpow1, ← hpow2]
        _ = ((n - (k + r) : ℕ) : ℝ) * p *
              ((n.choose (k + r) : ℝ) * p ^ (k + r) * (1 - p) ^ (n - (k + r))) := by ring
    rw [hreq]
    set denom : ℝ := ((k + r + 1 : ℕ) : ℝ) * (1 - p)
    have hdenom_pos : 0 < denom := by positivity
    set u : ℝ := ((n : ℝ) * p - k - (r + 1) + p) / denom
    have h1u : ((n - (k + r) : ℕ) : ℝ) * p / denom = 1 + u := by
      dsimp [u, denom]
      rw [Nat.cast_sub hkr_lt.le]
      field_simp [hdenom_pos.ne']
      push_cast; ring
    rw [h1u]
    have hdenom_diff : |denom - (m : ℝ) / 2| ≤ 40 * Real.sqrt m := by
      have hk_lo : (m : ℝ) - 40 * Real.sqrt m ≤ (k : ℝ) := by linarith [(abs_le.mp hk).1]
      have hk_hi : (k : ℝ) ≤ (m : ℝ) + 40 * Real.sqrt m := by linarith [(abs_le.mp hk).2]
      have hr_le : (r : ℝ) ≤ 32 * Real.sqrt m := by
        have : (r : ℝ) ≤ (L : ℝ) := by exact_mod_cast hr.le
        linarith
      have hkr_lo : (m : ℝ) - 40 * Real.sqrt m ≤ ((k + r + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hkr_hi : ((k + r + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 73 * Real.sqrt m := by
        push_cast; linarith
      have h1p_lo : 1 / 2 - 2 / Real.sqrt m ≤ 1 - p := by linarith
      have h1p_hi : 1 - p ≤ 1 / 2 := by linarith
      have hmul_hi : denom ≤ ((m : ℝ) + 73 * Real.sqrt m) * (1 / 2) :=
        mul_le_mul hkr_hi h1p_hi h1p_pos.le (by linarith)
      have hmul_lo : ((m : ℝ) - 40 * Real.sqrt m) * (1 / 2 - 2 / Real.sqrt m) ≤ denom :=
        mul_le_mul hkr_lo h1p_lo (by
          have : 2 / Real.sqrt m ≤ 1 / 100 := by rw [div_le_iff₀ hsm_pos]; linarith
          linarith) (by linarith)
      have hsq_sm : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (by linarith)
      have hm_div : (m : ℝ) / Real.sqrt m = Real.sqrt m := by
        rw [div_eq_iff hsm_pos.ne', hsq_sm]
      have hlo_simp : ((m : ℝ) - 40 * Real.sqrt m) * (1 / 2 - 2 / Real.sqrt m) =
          (m : ℝ) / 2 - 22 * Real.sqrt m + 80 := by
        have h1 : (m : ℝ) * (2 / Real.sqrt m) = 2 * Real.sqrt m := by
          rw [← mul_div_assoc, mul_comm (m : ℝ) 2, mul_div_assoc, hm_div]
        have h2 : 40 * Real.sqrt m * (2 / Real.sqrt m) = 80 := by
          field_simp [hsm_pos.ne']; ring
        linarith [show ((m : ℝ) - 40 * Real.sqrt m) * (1 / 2 - 2 / Real.sqrt m) =
          (m : ℝ) / 2 - (m : ℝ) * (2 / Real.sqrt m) - 20 * Real.sqrt m +
          40 * Real.sqrt m * (2 / Real.sqrt m) by ring]
      rw [hlo_simp] at hmul_lo
      rw [abs_le]; constructor <;> linarith
    have hsm_le_m : 240 * Real.sqrt m ≤ (m : ℝ) := by
      have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (by linarith)
      have : 240 * Real.sqrt m ≤ Real.sqrt m * Real.sqrt m :=
        mul_le_mul_of_nonneg_right (by linarith) hsm_pos.le
      linarith
    have hdenom_lo : (m : ℝ) / 3 ≤ denom := by
      have := (abs_le.mp hdenom_diff).1
      linarith
    have hnum_abs : |(n : ℝ) * p - k - (r + 1) + p| ≤ 60 * Real.sqrt m := by
      have hnpk : (n : ℝ) * p - k = z' * s := by
        dsimp [z', s]; exact (div_mul_cancel₀ _ hs_pos.ne').symm
      have hr_le : (r : ℝ) ≤ 32 * Real.sqrt m := by
        have : (r : ℝ) ≤ (L : ℝ) := by exact_mod_cast hr.le
        linarith
      have hzs_hi : z' * s ≤ 26 * Real.sqrt m := by
        calc z' * s ≤ 26 * s := mul_le_mul_of_nonneg_right hz'_hi hs_pos.le
          _ ≤ 26 * Real.sqrt m := mul_le_mul_of_nonneg_left hs_le (by norm_num)
      have hzs_lo : (-1 / 50 : ℝ) * Real.sqrt m ≤ z' * s := by
        calc (-1 / 50 : ℝ) * Real.sqrt m ≤ (-1 / 50 : ℝ) * s := by linarith
          _ ≤ z' * s := mul_le_mul_of_nonneg_right hz'_lo hs_pos.le
      rw [hnpk, abs_le]; constructor <;> linarith
    have hu_abs : |u| ≤ 180 / Real.sqrt m := by
      dsimp [u]
      rw [abs_div, abs_of_pos hdenom_pos, div_le_div_iff₀ hdenom_pos hsm_pos]
      have hsq_sm : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (by linarith)
      calc |(n : ℝ) * p - k - (r + 1) + p| * Real.sqrt m
          ≤ (60 * Real.sqrt m) * Real.sqrt m := mul_le_mul_of_nonneg_right hnum_abs hsm_pos.le
        _ = 60 * (m : ℝ) := by rw [mul_assoc, hsq_sm]
        _ ≤ 180 * denom := by linarith
    have hu_le_quarter : |u| ≤ 1 / 4 := by
      have : 180 / Real.sqrt m ≤ 1 / 4 := by rw [div_le_iff₀ hsm_pos]; linarith
      linarith
    have hexp_u := one_add_ge_exp_sub_sq_u4 hu_le_quarter
    refine le_trans (Real.exp_le_exp.mpr ?_) hexp_u
    have hu_sq : u ^ 2 ≤ 32400 / (m : ℝ) := by
      have h1 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      rw [h1]
      calc |u| ^ 2 ≤ (180 / Real.sqrt m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
        _ = 32400 / (m : ℝ) := by rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
    have hdiff_frac : |u - ((n : ℝ) * p - k - (r + 1) + p) / ((m : ℝ) / 2)| ≤ 14400 / (m : ℝ) := by
      dsimp [u]
      have hm2_pos : (0 : ℝ) < (m : ℝ) / 2 := by linarith
      have heq : ((n : ℝ) * p - k - (r + 1) + p) / denom -
          ((n : ℝ) * p - k - (r + 1) + p) / ((m : ℝ) / 2) =
          ((n : ℝ) * p - k - (r + 1) + p) * ((m : ℝ) / 2 - denom) / (denom * ((m : ℝ) / 2)) := by
        field_simp [hdenom_pos.ne', hm2_pos.ne']
      rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos hdenom_pos hm2_pos), abs_sub_comm]
      have hnum_prod : |(n : ℝ) * p - k - (r + 1) + p| * |denom - (m : ℝ) / 2| ≤ 2400 * (m : ℝ) := by
        have hsq_sm : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (by linarith)
        calc |(n : ℝ) * p - k - (r + 1) + p| * |denom - (m : ℝ) / 2|
            ≤ (60 * Real.sqrt m) * (40 * Real.sqrt m) :=
              mul_le_mul hnum_abs hdenom_diff (abs_nonneg _) (by positivity)
          _ = 2400 * (m : ℝ) := by nlinarith
      have hden_prod : (m : ℝ) ^ 2 / 6 ≤ denom * ((m : ℝ) / 2) := by
        calc (m : ℝ) ^ 2 / 6 = ((m : ℝ) / 3) * ((m : ℝ) / 2) := by ring
          _ ≤ denom * ((m : ℝ) / 2) := mul_le_mul_of_nonneg_right hdenom_lo hm2_pos.le
      rw [div_le_div_iff₀ (mul_pos hdenom_pos hm2_pos) (by linarith)]
      calc |(n : ℝ) * p - k - (r + 1) + p| * |denom - (m : ℝ) / 2| * (m : ℝ)
          ≤ (2400 * (m : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_right hnum_prod (by linarith)
        _ = 14400 * ((m : ℝ) ^ 2 / 6) := by ring
        _ ≤ 14400 * (denom * ((m : ℝ) / 2)) := mul_le_mul_of_nonneg_left hden_prod (by norm_num)
    have hp_term : 0 ≤ p / ((m : ℝ) / 2) := by positivity
    have hlow := (abs_le.mp hdiff_frac).1
    have hsplit : ((n : ℝ) * p - k - (r + 1) + p) / ((m : ℝ) / 2) =
        ((n : ℝ) * p - k - (r + 1)) / ((m : ℝ) / 2) + p / ((m : ℝ) / 2) := by ring
    have h468 : (32400 : ℝ) / (m : ℝ) + 14400 / (m : ℝ) ≤ 50000 / (m : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
    linarith
  -- Step 2: Telescope product over r = 0 .. i - 1
  have hterm_ge : ∀ i : ℕ, i ≤ L →
      Real.exp (-2 / 100000) * Real.exp (z' * (i * h) - (i * h) ^ 2 / 2) ≤
        binomProb n p (k + i) / binomProb n p k := by
    intro i hi
    have hprod_eq : binomProb n p (k + i) / binomProb n p k =
        ∏ r ∈ Finset.range i, (binomProb n p (k + r + 1) / binomProb n p (k + r)) := by
      induction i with
      | zero => simp [hbp_pos.ne']
      | succ i ih =>
        rw [Finset.prod_range_succ, ← ih (by omega)]
        have hbp_ki_pos : 0 < binomProb n p (k + i) := by
          unfold binomProb
          have hcp : 0 < n.choose (k + i) := Nat.choose_pos (by omega)
          positivity
        rw [show k + (i + 1) = k + i + 1 by omega]
        field_simp [hbp_pos.ne', hbp_ki_pos.ne']
    rw [hprod_eq]
    have hprod_ge : ∏ r ∈ Finset.range i,
        Real.exp (((n : ℝ) * p - k - (r + 1)) / ((m : ℝ) / 2) - 50000 / (m : ℝ)) ≤
        ∏ r ∈ Finset.range i, (binomProb n p (k + r + 1) / binomProb n p (k + r)) :=
      Finset.prod_le_prod (fun r _ => (Real.exp_pos _).le) fun r hr =>
        hratio_step r (lt_of_lt_of_le (Finset.mem_range.mp hr) hi)
    rw [← Real.exp_sum] at hprod_ge
    refine le_trans ?_ hprod_ge
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsum_r_all : ∀ j : ℕ, ∑ r ∈ Finset.range j, (r : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
      intro j; induction j with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hsum_r := hsum_r_all i
    have hsum_eval : ∑ r ∈ Finset.range i,
        (((n : ℝ) * p - k - (r + 1)) / ((m : ℝ) / 2) - 50000 / (m : ℝ)) =
        (i : ℝ) * ((n : ℝ) * p - k) / ((m : ℝ) / 2) -
        ((i : ℝ) * ((i : ℝ) + 1) / 2) / ((m : ℝ) / 2) - (i : ℝ) * (50000 / (m : ℝ)) := by
      have h1 : ∀ r : ℕ, (((n : ℝ) * p - k - ((r : ℝ) + 1)) / ((m : ℝ) / 2) - 50000 / (m : ℝ)) =
          (((n : ℝ) * p - k - 1) / ((m : ℝ) / 2) - 50000 / (m : ℝ)) - (r : ℝ) / ((m : ℝ) / 2) := by
        intro r; ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div, hsum_r]
      ring
    rw [hsum_eval]
    have hz_term : (i : ℝ) * ((n : ℝ) * p - k) / ((m : ℝ) / 2) = z' * (i * h) := by
      dsimp [z', h]; rw [← hs_sq, Real.sqrt_sq hs_pos.le]; field_simp [hs_pos.ne']
    have hi2_term : ((i : ℝ) ^ 2 / 2) / ((m : ℝ) / 2) = (i * h) ^ 2 / 2 := by
      dsimp [h]; rw [← hs_sq]; field_simp [hs_pos.ne']
    have hi_le : (i : ℝ) ≤ 32 * Real.sqrt m := by
      have : (i : ℝ) ≤ (L : ℝ) := by exact_mod_cast hi
      linarith
    have hsq_sm : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (by linarith)
    have herr : (i : ℝ) / 2 / ((m : ℝ) / 2) + (i : ℝ) * (50000 / (m : ℝ)) ≤ 2 / 100000 := by
      have h1 : (i : ℝ) / 2 / ((m : ℝ) / 2) + (i : ℝ) * (50000 / (m : ℝ)) =
          50001 * (i : ℝ) / (m : ℝ) := by ring
      rw [h1, div_le_iff₀ (by linarith)]
      have hsq_sm2 : 50001 * (32 * Real.sqrt m) ≤ (2 / 100000 : ℝ) * (m : ℝ) := by
        have h2 : (50001 * 32 : ℝ) * Real.sqrt m ≤ (2 / 100000 : ℝ) * (Real.sqrt m * Real.sqrt m) := by
          have : (50001 * 32 : ℝ) ≤ (2 / 100000 : ℝ) * Real.sqrt m := by linarith
          calc (50001 * 32 : ℝ) * Real.sqrt m ≤ ((2 / 100000 : ℝ) * Real.sqrt m) * Real.sqrt m :=
                mul_le_mul_of_nonneg_right this hsm_pos.le
            _ = (2 / 100000 : ℝ) * (Real.sqrt m * Real.sqrt m) := by ring
        rw [hsq_sm] at h2; linarith
      linarith
    have hsub_eq : ((i : ℝ) * ((i : ℝ) + 1) / 2) / ((m : ℝ) / 2) =
        ((i : ℝ) ^ 2 / 2) / ((m : ℝ) / 2) + (i : ℝ) / 2 / ((m : ℝ) / 2) := by ring
    linarith
  -- Step 3: Compare Riemann sum to integral
  let f : ℝ → ℝ := fun x => Real.exp (z' * x - x ^ 2 / 2)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hriemann : ∀ i : ℕ,
      Real.exp (-30 * h) * ∫ x in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), f x ≤ h * f ((i : ℝ) * h) := by
    intro i
    have ha_le : (i : ℝ) * h ≤ ((i + 1 : ℕ) : ℝ) * h := by push_cast; linarith
    have hpt : ∀ x ∈ Set.uIcc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h),
        Real.exp (-30 * h) * f x ≤ f ((i : ℝ) * h) := by
      intro x hx
      rw [Set.uIcc_of_le ha_le] at hx
      dsimp [f]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdx_nn : 0 ≤ x - (i : ℝ) * h := by linarith [hx.1]
      have hdx_le : x - (i : ℝ) * h ≤ h := by
        have : ((i + 1 : ℕ) : ℝ) * h = (i : ℝ) * h + h := by push_cast; ring
        linarith [hx.2]
      have hi_nn : 0 ≤ (i : ℝ) * h := by positivity
      have heq : (z' * x - x ^ 2 / 2) - (z' * ((i : ℝ) * h) - ((i : ℝ) * h) ^ 2 / 2) =
          (z' - (i : ℝ) * h) * (x - (i : ℝ) * h) - (x - (i : ℝ) * h) ^ 2 / 2 := by ring
      nlinarith [sq_nonneg (x - (i : ℝ) * h)]
    have hint := intervalIntegral.integral_mono_on ha_le
      ((hf_cont.intervalIntegrable (μ := volume) _ _).const_mul _) intervalIntegrable_const
      (fun x hx => hpt x (by rwa [Set.uIcc_of_le ha_le]))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint
    have hlen : ((i + 1 : ℕ) : ℝ) * h - (i : ℝ) * h = h := by push_cast; ring
    rw [hlen] at hint
    exact hint
  have hsum_int : Real.exp (-30 * h) * ∫ x in (0 : ℝ)..((L : ℝ) * h), f x ≤
      ∑ i ∈ Finset.range L, h * f ((i : ℝ) * h) := by
    have hsplit_int : ∫ x in (0 : ℝ)..((L : ℝ) * h), f x =
        ∑ i ∈ Finset.range L, ∫ x in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), f x := by
      induction L with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ← ih]
        exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
    rw [hsplit_int, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hriemann i
  -- Step 4: Evaluate integral in terms of Phi
  have hint_eval : ∫ x in (0 : ℝ)..((L : ℝ) * h), f x =
      Real.exp (z' ^ 2 / 2) * (Phi z' - Phi (z' - (L : ℝ) * h)) := by
    have hf_rew : ∀ x : ℝ, f x = Real.exp (z' ^ 2 / 2) * gpdf (z' - x) := fun x => by
      dsimp [f]; unfold gpdf; rw [← Real.exp_add]; congr 1; ring
    simp_rw [hf_rew]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left gpdf z' (a := (0 : ℝ)) (b := (L : ℝ) * h)
    simp only [sub_zero] at hsub
    rw [hsub]
    unfold Phi
    have hg_cont : Continuous gpdf := by unfold gpdf; fun_prop
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 (z' - (L : ℝ) * h))
      (hg_cont.intervalIntegrable (z' - (L : ℝ) * h) z')
    linarith
  -- Step 5: Lower bound binomTail / binomProb
  have htail_lb : h * (binomTail n p k / binomProb n p k) ≥
      Real.exp (-2 / 100000 - 30 * h) * (Real.exp (z' ^ 2 / 2) * (Phi z' - 1 / 10000)) := by
    have hsub_fin : Finset.image (fun i => k + i) (Finset.range L) ⊆
        (Finset.range (n + 1)).filter (k ≤ ·) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      have hiL : i < L := Finset.mem_range.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.le_add_right k i⟩
    have htail_sum : ∑ i ∈ Finset.range L, binomProb n p (k + i) / binomProb n p k ≤
        binomTail n p k / binomProb n p k := by
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ hbp_pos.le
      unfold binomTail
      calc ∑ i ∈ Finset.range L, binomProb n p (k + i)
          = ∑ j ∈ Finset.image (fun i => k + i) (Finset.range L), binomProb n p j := by
            rw [Finset.sum_image]; intro a _ b _ hab; dsimp only at hab; omega
        _ ≤ ∑ j ∈ (Finset.range (n + 1)).filter (k ≤ ·), binomProb n p j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun j _ _ => by
              unfold binomProb; positivity
    have hphi_tail : Phi (z' - (L : ℝ) * h) ≤ 1 / 10000 := by
      have hle5 : z' - (L : ℝ) * h ≤ -5 := by linarith
      have hg_cont : Continuous gpdf := by unfold gpdf; fun_prop
      have hmono : Phi (z' - (L : ℝ) * h) ≤ Phi (-5) := by
        unfold Phi
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hg_cont.intervalIntegrable 0 (z' - (L : ℝ) * h))
          (hg_cont.intervalIntegrable (z' - (L : ℝ) * h) (-5))
        have hnn : 0 ≤ ∫ t in (z' - (L : ℝ) * h)..(-5 : ℝ), gpdf t :=
          intervalIntegral.integral_nonneg hle5 (fun t _ => (Real.exp_pos _).le)
        linarith
      linarith [Phi_neg_five_le_u4]
    have hsum_terms : Real.exp (-2 / 100000) * (∑ i ∈ Finset.range L, h * f ((i : ℝ) * h)) ≤
        h * (∑ i ∈ Finset.range L, binomProb n p (k + i) / binomProb n p k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hiL : i ≤ L := (Finset.mem_range.mp hi).le
      have := hterm_ge i hiL
      have hm1 := mul_le_mul_of_nonneg_left this hh_pos.le
      dsimp [f]
      linarith
    have h1 := mul_le_mul_of_nonneg_left hsum_int (Real.exp_pos (-2 / 100000)).le
    rw [← mul_assoc, ← Real.exp_add, hint_eval] at h1
    have h2 := mul_le_mul_of_nonneg_left htail_sum hh_pos.le
    have h3 : Real.exp (z' ^ 2 / 2) * (Phi z' - 1 / 10000) ≤
        Real.exp (z' ^ 2 / 2) * (Phi z' - Phi (z' - (L : ℝ) * h)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-2 / 100000 + -30 * h)).le
    have heq_e : (-2 / 100000 : ℝ) + -30 * h = -2 / 100000 - 30 * h := by ring
    rw [heq_e] at h1 h4
    linarith
  -- Step 6: Invert to get s * (B / T) ≤ millsR z' + 1 / 10000
  have hPhi_ge : (12 / 10 : ℝ) ≤ Phi z' := by
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hspi : (125 / 100 : ℝ) ≤ Real.sqrt (Real.pi / 2) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hg_cont : Continuous gpdf := by unfold gpdf; fun_prop
    have hmono : Phi (-1 / 50) ≤ Phi z' := by
      unfold Phi
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable 0 (-1 / 50)) (hg_cont.intervalIntegrable (-1 / 50) z')
      have hnn : 0 ≤ ∫ t in (-1 / 50 : ℝ)..z', gpdf t :=
        intervalIntegral.integral_nonneg hz'_lo (fun t _ => (Real.exp_pos _).le)
      linarith
    have hneg : ∫ t in (0 : ℝ)..(-1 / 50 : ℝ), gpdf t ≥ -1 / 50 := by
      rw [intervalIntegral.integral_symm]
      have hle : ∫ t in (-1 / 50 : ℝ)..0, gpdf t ≤ ∫ _ in (-1 / 50 : ℝ)..0, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) (hg_cont.intervalIntegrable _ _)
          intervalIntegrable_const (fun t _ => by unfold gpdf; exact Real.exp_le_one_iff.mpr (by nlinarith))
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
      linarith
    unfold Phi at hmono ⊢
    linarith
  have hPhi_pos : 0 < Phi z' := by linarith
  have hr_le1 : millsR z' ≤ 1 := by
    unfold millsR
    rw [div_le_one hPhi_pos]
    have : gpdf z' ≤ 1 := by unfold gpdf; exact Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hexp_ge : (9999 / 10000 : ℝ) ≤ Real.exp (-2 / 100000 - 30 * h) := by
    have h1 := Real.add_one_le_exp (-2 / 100000 - 30 * h)
    linarith
  have hPhi_sub : (9999 / 10000 : ℝ) * Phi z' ≤ Phi z' - 1 / 10000 := by linarith
  have hlb_simp : (9998 / 10000 : ℝ) * (Real.exp (z' ^ 2 / 2) * Phi z') ≤
      h * (binomTail n p k / binomProb n p k) := by
    have h1 : (9999 / 10000 : ℝ) * ((9999 / 10000 : ℝ) * (Real.exp (z' ^ 2 / 2) * Phi z')) ≤
        Real.exp (-2 / 100000 - 30 * h) * (Real.exp (z' ^ 2 / 2) * (Phi z' - 1 / 10000)) := by
      refine mul_le_mul hexp_ge ?_ (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left hPhi_sub (Real.exp_pos (z' ^ 2 / 2)).le
      linarith
    have h2 : (9998 / 10000 : ℝ) ≤ (9999 / 10000 : ℝ) * (9999 / 10000 : ℝ) := by norm_num
    have h3 : 0 ≤ Real.exp (z' ^ 2 / 2) * Phi z' := by positivity
    nlinarith
  have hinv_mills : Real.exp (z' ^ 2 / 2) * Phi z' = (millsR z')⁻¹ := by
    unfold millsR gpdf
    rw [inv_div, eq_div_iff (Real.exp_pos _).ne', mul_right_comm, ← Real.exp_add,
      show z' ^ 2 / 2 + -z' ^ 2 / 2 = 0 by ring, Real.exp_zero, one_mul]
  rw [hinv_mills] at hlb_simp
  have hr_pos : 0 < millsR z' := by unfold millsR gpdf; positivity
  have htail_pos : 0 < binomTail n p k := by
    have hpos_lhs : 0 < (9998 / 10000 : ℝ) * (millsR z')⁻¹ := by positivity
    have hpos_rhs : 0 < h * (binomTail n p k / binomProb n p k) := lt_of_lt_of_le hpos_lhs hlb_simp
    have : 0 < binomTail n p k / binomProb n p k := pos_of_mul_pos_right hpos_rhs hh_pos.le
    exact (div_pos_iff_of_pos_right hbp_pos).mp this
  have hmain : s * (binomProb n p k / binomTail n p k) ≤ millsR z' / (9998 / 10000 : ℝ) := by
    have hprod_ge : (9998 / 10000 : ℝ) * (s * (binomProb n p k / binomTail n p k)) ≤ millsR z' := by
      have hmul := mul_le_mul_of_nonneg_right hlb_simp (mul_pos hr_pos (mul_pos hs_pos (div_pos hbp_pos htail_pos))).le
      have heq1 : (9998 / 10000 : ℝ) * (millsR z')⁻¹ * (millsR z' * (s * (binomProb n p k / binomTail n p k))) =
          (9998 / 10000 : ℝ) * (s * (binomProb n p k / binomTail n p k)) := by
        field_simp [hr_pos.ne']
      have heq2 : h * (binomTail n p k / binomProb n p k) * (millsR z' * (s * (binomProb n p k / binomTail n p k))) =
          millsR z' := by
        dsimp [h]; field_simp [hs_pos.ne', hbp_pos.ne', htail_pos.ne']
      linarith
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have : millsR z' / (9998 / 10000 : ℝ) ≤ millsR z' + 3 / 10000 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  linarith


/- ### Section 4: Graph probability, derivative, conditioning, and 1D/2D double counting -/

private lemma bernWeight_pos_u4 {α : Type*} [Fintype α] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x : α → Bool) : 0 < bernWeight_u4 p x := by
  unfold bernWeight_u4; refine Finset.prod_pos fun i _ => ?_; split_ifs <;> linarith

private lemma bernWeight_eq_pow_u4 {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) (x : α → Bool) :
    bernWeight_u4 p x =
      p ^ (Finset.univ.filter (fun i => x i = true)).card *
      (1 - p) ^ (Fintype.card α - (Finset.univ.filter (fun i => x i = true)).card) := by
  unfold bernWeight_u4
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => x i = true)]
  have hp1 : ∏ i ∈ Finset.univ.filter (fun i => x i = true), (if x i then p else 1 - p) =
      p ^ (Finset.univ.filter (fun i => x i = true)).card := by
    have : ∀ i ∈ Finset.univ.filter (fun i => x i = true), (if x i then p else 1 - p) = p := by
      intro i hi; simp [(Finset.mem_filter.mp hi).2]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
  have hp2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ x i = true), (if x i then p else 1 - p) =
      (1 - p) ^ (Fintype.card α - (Finset.univ.filter (fun i => x i = true)).card) := by
    have : ∀ i ∈ Finset.univ.filter (fun i => ¬ x i = true), (if x i then p else 1 - p) = 1 - p := by
      intro i hi; have hxi : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2; simp [hxi]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    congr 1
    have htot := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : α => x i = true) (f := fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at htot
    omega
  rw [hp1, hp2]

/- ### Part 4A: Abstract LYM / 1D Double-Counting Slice Lemma -/

private lemma lym_slice_bound_u4 {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (F : (α → Bool) → Prop) [DecidablePred F]
    (hF_inc : ∀ x y : α → Bool, (∀ i, x i ≤ y i) → F x → F y)
    (hF_min : ∀ x : α → Bool, F x → k ≤ (Finset.univ.filter (fun i => x i = true)).card) :
    (∑ x : α → Bool, if F x ∧ (Finset.univ.filter (fun i => x i = true)).card = k then bernWeight_u4 p x else 0) *
      binomTail (Fintype.card α) p k ≤
    (∑ x : α → Bool, if F x then bernWeight_u4 p x else 0) *
      binomProb (Fintype.card α) p k := by
  classical
  set n := Fintype.card α
  let cardT : (α → Bool) → ℕ := fun x => (Finset.univ.filter (fun i => x i = true)).card
  let L : ℕ → Finset (α → Bool) := fun j => Finset.univ.filter (fun x => F x ∧ cardT x = j)
  have hsum_L : ∀ j, (∑ x : α → Bool, if F x ∧ cardT x = j then bernWeight_u4 p x else 0) =
      (L j).card * (p ^ j * (1 - p) ^ (n - j)) := by
    intro j
    rw [← Finset.sum_filter]
    have hconst : ∀ x ∈ L j, bernWeight_u4 p x = p ^ j * (1 - p) ^ (n - j) := by
      intro x hx
      have hc : (Finset.univ.filter (fun i => x i = true)).card = j := (Finset.mem_filter.mp hx).2.2
      rw [bernWeight_eq_pow_u4, hc]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hsum_F : (∑ x : α → Bool, if F x then bernWeight_u4 p x else 0) =
      ∑ j ∈ (Finset.range (n + 1)).filter (k ≤ ·), (L j).card * (p ^ j * (1 - p) ^ (n - j)) := by
    simp_rw [← hsum_L]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hFx : F x
    · rw [if_pos hFx]
      have hle : cardT x ≤ n := Finset.card_filter_le _ _
      have hge : k ≤ cardT x := hF_min x hFx
      have heq : (∑ j ∈ (Finset.range (n + 1)).filter (k ≤ ·),
          if F x ∧ cardT x = j then bernWeight_u4 p x else 0) =
          ∑ j ∈ (Finset.range (n + 1)).filter (k ≤ ·),
          if cardT x = j then bernWeight_u4 p x else 0 :=
        Finset.sum_congr rfl fun j _ => by simp [hFx]
      rw [heq, Finset.sum_ite_eq, if_pos]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hge⟩
    · rw [if_neg hFx]
      simp [hFx]
  -- Double counting: for k ≤ j ≤ n, (L k).card * n.choose j ≤ (L j).card * n.choose k
  have hlym : ∀ j, k ≤ j → j ≤ n → (L k).card * n.choose j ≤ (L j).card * n.choose k := by
    intro j hkj hjn
    let P : Finset ((α → Bool) × (α → Bool)) :=
      (L k ×ˢ L j).filter (fun yz => ∀ i, yz.1 i ≤ yz.2 i)
    -- Lower bound on P.card: each y ∈ L k has (n - k).choose (j - k) extensions z ∈ L j
    have hP_lo : (L k).card * (n - k).choose (j - k) ≤ P.card := by
      have hfib : P.card = ∑ y ∈ L k, ((L j).filter (fun z => ∀ i, y i ≤ z i)).card := by
        simp only [P, Finset.card_filter, Finset.sum_product]
      rw [hfib]
      calc (L k).card * (n - k).choose (j - k)
          = ∑ _ ∈ L k, (n - k).choose (j - k) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ L k, ((L j).filter (fun z => ∀ i, y i ≤ z i)).card := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hFy : F y := (Finset.mem_filter.mp hy).2.1
          have hcy : cardT y = k := (Finset.mem_filter.mp hy).2.2
          let sy := Finset.univ.filter (fun i : α => y i = false)
          have hsy_card : sy.card = n - k := by
            have htot := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
              (p := fun i : α => y i = true) (f := fun _ => (1 : ℕ))
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at htot
            have heq : sy = Finset.univ.filter (fun i : α => ¬ y i = true) := by
              ext i; simp [sy]
            rw [heq]; change (Finset.univ.filter (fun i : α => ¬ y i = true)).card = n - k
            dsimp [cardT] at hcy; omega
          rw [← hsy_card, ← Finset.card_powersetCard (j - k) sy]
          refine Finset.card_le_card_of_injOn (fun A i => if i ∈ A then true else y i) ?_ ?_
          · intro A hA
            rcases Finset.mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
            simp only [Finset.mem_coe, Finset.mem_filter, L, Finset.mem_univ, true_and]
            have hle : ∀ i, y i ≤ (if i ∈ A then true else y i) := fun i => by
              split_ifs <;> simp
            have hFz : F (fun i => if i ∈ A then true else y i) := hF_inc y _ hle hFy
            have hcz : cardT (fun i => if i ∈ A then true else y i) = j := by
              have hdisj : Disjoint (Finset.univ.filter (fun i => y i = true)) A := by
                rw [Finset.disjoint_left]
                intro i hi1 hi2
                have h1 : y i = true := (Finset.mem_filter.mp hi1).2
                have h2 : y i = false := (Finset.mem_filter.mp (hAsub hi2)).2
                rw [h1] at h2; exact Bool.noConfusion h2
              have hunion : Finset.univ.filter (fun i => (if i ∈ A then true else y i) = true) =
                  (Finset.univ.filter (fun i => y i = true)) ∪ A := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                by_cases hi : i ∈ A <;> simp [hi]
              dsimp only [cardT]
              rw [hunion, Finset.card_union_of_disjoint hdisj, hAcard]
              dsimp [cardT] at hcy; omega
            exact ⟨⟨hFz, hcz⟩, hle⟩
          · intro A1 hA1 A2 hA2 heq
            have hA1sub := (Finset.mem_powersetCard.mp hA1).1
            have hA2sub := (Finset.mem_powersetCard.mp hA2).1
            ext i
            have hi := congrFun heq i
            by_cases h1 : i ∈ A1 <;> by_cases h2 : i ∈ A2
            · simp [h1, h2]
            · simp only [h1, h2, ite_true, ite_false] at hi
              have hyf : y i = false := (Finset.mem_filter.mp (hA1sub h1)).2
              rw [hyf] at hi; exact Bool.noConfusion hi
            · simp only [h1, h2, ite_true, ite_false] at hi
              have hyf : y i = false := (Finset.mem_filter.mp (hA2sub h2)).2
              rw [hyf] at hi; exact Bool.noConfusion hi
            · simp [h1, h2]
    -- Upper bound on P.card: each z ∈ L j has at most j.choose k sub-elements y ∈ L k
    have hP_hi : P.card ≤ (L j).card * j.choose k := by
      have hfib : P.card = ∑ z ∈ L j, ((L k).filter (fun y => ∀ i, y i ≤ z i)).card := by
        simp only [P, Finset.card_filter, Finset.sum_product_right]
      rw [hfib]
      calc ∑ z ∈ L j, ((L k).filter (fun y => ∀ i, y i ≤ z i)).card
          ≤ ∑ _ ∈ L j, j.choose k := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hcz : cardT z = j := (Finset.mem_filter.mp hz).2.2
            let sz := Finset.univ.filter (fun i : α => z i = true)
            have hsz_card : sz.card = j := hcz
            rw [← hsz_card, ← Finset.card_powersetCard k sz]
            refine Finset.card_le_card_of_injOn (fun y => Finset.univ.filter (fun i => y i = true)) ?_ ?_
            · intro y hy
              rcases Finset.mem_filter.mp hy with ⟨hyL, hle⟩
              have hcy : cardT y = k := (Finset.mem_filter.mp hyL).2.2
              refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨?_, hcy⟩)
              intro i hi
              have hyi : y i = true := (Finset.mem_filter.mp hi).2
              have hzi := hle i; rw [hyi] at hzi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Bool.eq_true_of_true_le hzi⟩
            · intro y1 _ y2 _ heq
              dsimp only at heq
              ext i
              have hi : i ∈ Finset.univ.filter (fun i => y1 i = true) ↔
                  i ∈ Finset.univ.filter (fun i => y2 i = true) := by rw [heq]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              cases h1 : y1 i <;> cases h2 : y2 i <;> simp_all
        _ = (L j).card * j.choose k := by rw [Finset.sum_const, smul_eq_mul]
    have hcomb : (L k).card * (n - k).choose (j - k) ≤ (L j).card * j.choose k := le_trans hP_lo hP_hi
    have hcmul : n.choose j * j.choose k = n.choose k * (n - k).choose (j - k) := by
      exact Nat.choose_mul hkj
    have hjk_pos : 0 < j.choose k := Nat.choose_pos hkj
    have hmul : (L k).card * n.choose j * j.choose k ≤ (L j).card * n.choose k * j.choose k := by
      calc (L k).card * n.choose j * j.choose k
          = (L k).card * (n.choose j * j.choose k) := by ring
        _ = (L k).card * (n.choose k * (n - k).choose (j - k)) := by rw [← hcmul]
        _ = ((L k).card * (n - k).choose (j - k)) * n.choose k := by ring
        _ ≤ ((L j).card * j.choose k) * n.choose k := Nat.mul_le_mul_right _ hcomb
        _ = (L j).card * n.choose k * j.choose k := by ring
    exact Nat.le_of_mul_le_mul_right hmul hjk_pos
  -- Multiply by weights and sum over j ≥ k
  rw [hsum_L k, hsum_F]
  unfold binomTail
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  have hkj : k ≤ j := (Finset.mem_filter.mp hj).2
  have hlymR : ((L k).card : ℝ) * (n.choose j : ℝ) ≤ ((L j).card : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast hlym j hkj hjn
  have hw_nn : 0 ≤ (p ^ k * (1 - p) ^ (n - k)) * (p ^ j * (1 - p) ^ (n - j)) := by
    have h1p : 0 ≤ 1 - p := by linarith
    positivity
  unfold binomProb
  have hmul := mul_le_mul_of_nonneg_right hlymR hw_nn
  linarith

/- ### Part 4B: Derivative of bernWeight_u4 and log P -/

private lemma hasDerivAt_bernWeight_u4 {α : Type*} [Fintype α] [DecidableEq α]
    (x : α → Bool) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun q => bernWeight_u4 q x)
      (bernWeight_u4 p x * ((((Finset.univ.filter (fun i => x i = true)).card : ℝ) -
        (Fintype.card α : ℝ) * p) / (p * (1 - p)))) p := by
  set c := (Finset.univ.filter (fun i => x i = true)).card
  set N := Fintype.card α
  have hcN : c ≤ N := Finset.card_filter_le _ _
  have heq : (fun q => bernWeight_u4 q x) = fun q => q ^ c * (1 - q) ^ (N - c) := by
    ext q; exact bernWeight_eq_pow_u4 q x
  rw [heq, bernWeight_eq_pow_u4]
  have hd1 : HasDerivAt (fun q : ℝ => q ^ c) ((c : ℝ) * p ^ (c - 1)) p := hasDerivAt_pow c p
  have hd2 : HasDerivAt (fun q : ℝ => (1 - q) ^ (N - c))
      (-(((N - c : ℕ) : ℝ) * (1 - p) ^ (N - c - 1))) p := by
    have hsub : HasDerivAt (fun q : ℝ => 1 - q) (-1) p := (hasDerivAt_id p).const_sub 1
    exact (hsub.pow (N - c)).congr_deriv (by ring)
  refine (hd1.mul hd2).congr_deriv ?_
  have h1p_ne : 1 - p ≠ 0 := by linarith
  have hterm1 : (c : ℝ) * p ^ (c - 1) * (1 - p) ^ (N - c) =
      p ^ c * (1 - p) ^ (N - c) * ((c : ℝ) / p) := by
    cases c with
    | zero => simp
    | succ c' =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hp0.ne']
  have hterm2 : p ^ c * -(((N - c : ℕ) : ℝ) * (1 - p) ^ (N - c - 1)) =
      -(p ^ c * (1 - p) ^ (N - c) * (((N - c : ℕ) : ℝ) / (1 - p))) := by
    cases hnc : N - c with
    | zero => simp
    | succ d =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [h1p_ne]
  rw [hterm1, hterm2, Nat.cast_sub hcN]
  field_simp [hp0.ne', h1p_ne]
  ring

/- ### Part 4C: EdgeIdx_u4, degrees, handshaking, and graph equivalence -/

private abbrev EdgeIdx_u4 (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

private def incEdges_u4 (n : ℕ) (v : Fin n) : Finset (EdgeIdx_u4 n) :=
  Finset.univ.filter (fun e => v ∈ e.val)

private def degBool_u4 {n : ℕ} (x : EdgeIdx_u4 n → Bool) (v : Fin n) : ℕ :=
  ((incEdges_u4 n v).filter (fun e => x e = true)).card

private def edgeCountBool_u4 {n : ℕ} (x : EdgeIdx_u4 n → Bool) : ℕ :=
  (Finset.univ.filter (fun e : EdgeIdx_u4 n => x e = true)).card

private lemma card_incEdges_u4 (n : ℕ) (v : Fin n) : (incEdges_u4 n v).card = n - 1 := by
  have hbij : (Finset.univ.filter (fun u : Fin n => u ≠ v)).card = (incEdges_u4 n v).card := by
    refine Finset.card_bij
      (fun u hu => ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr (Finset.mem_filter.mp hu).2.symm⟩) ?_ ?_ ?_
    · intro u _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v u⟩
    · intro u1 hu1 u2 hu2 heq
      have h1 : s(v, u1) = s(v, u2) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h.symm (Finset.mem_filter.mp hu2).2
    · rintro ⟨e, he⟩ hmem
      have hv : v ∈ e := (Finset.mem_filter.mp hmem).2
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩, Subtype.ext rfl⟩
        · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, Subtype.ext Sym2.eq_swap⟩
  rw [← hbij]
  have hfilt : (Finset.univ.filter (fun u : Fin n => u ≠ v)) = Finset.univ.erase v := by
    ext u; simp [Finset.mem_erase]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

private lemma handshaking_bool_u4 {n : ℕ} (x : EdgeIdx_u4 n → Bool) :
    ∑ v : Fin n, degBool_u4 x v = 2 * edgeCountBool_u4 x := by
  unfold degBool_u4 edgeCountBool_u4
  have h1 : ∀ v : Fin n, ((incEdges_u4 n v).filter (fun e => x e = true)).card =
      ∑ e ∈ Finset.univ.filter (fun e : EdgeIdx_u4 n => x e = true), if v ∈ e.val then 1 else 0 := by
    intro v
    rw [Finset.card_eq_sum_ones]
    have hfilt : (incEdges_u4 n v).filter (fun e => x e = true) =
        (Finset.univ.filter (fun e : EdgeIdx_u4 n => x e = true)).filter (fun e => v ∈ e.val) := by
      ext e; simp [incEdges_u4, and_comm]
    rw [hfilt, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e : EdgeIdx_u4 n, (∑ v : Fin n, if v ∈ e.val then (1 : ℕ) else 0) = 2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he
      have hset : Finset.univ.filter (fun v : Fin n => v ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      rw [← Finset.sum_filter, hset, Finset.sum_pair hab]
  calc ∑ e ∈ Finset.univ.filter (fun e : EdgeIdx_u4 n => x e = true),
          ∑ v : Fin n, (if v ∈ e.val then 1 else 0)
      = ∑ _ ∈ Finset.univ.filter (fun e : EdgeIdx_u4 n => x e = true), 2 :=
        Finset.sum_congr rfl fun e _ => h2 e
    _ = 2 * (Finset.univ.filter (fun e : EdgeIdx_u4 n => x e = true)).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_EdgeIdx_u4 (n : ℕ) : Fintype.card (EdgeIdx_u4 n) = n.choose 2 := by
  have h2 := handshaking_bool_u4 (n := n) (fun _ => true)
  have hlhs : ∑ v : Fin n, degBool_u4 (fun _ => true) v = n * (n - 1) := by
    have : ∀ v : Fin n, degBool_u4 (fun _ => true) v = n - 1 := fun v => by
      unfold degBool_u4; simp [card_incEdges_u4]
    simp [this]
  have hrhs : edgeCountBool_u4 (n := n) (fun _ => true) = Fintype.card (EdgeIdx_u4 n) := by
    unfold edgeCountBool_u4; simp
  rw [hlhs, hrhs] at h2
  have hch : n.choose 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
  omega

private noncomputable def graphEquivBool (n : ℕ) : SimpleGraph (Fin n) ≃ (EdgeIdx_u4 n → Bool) where
  toFun G e := by classical exact decide (e.val ∈ G.edgeSet)
  invFun x :=
    { Adj := fun u v => ∃ h : u ≠ v, x ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
      symm := ⟨fun u v ⟨h, hx⟩ => ⟨h.symm, by
        have heq : (⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr h.symm⟩ : EdgeIdx_u4 n) =
            ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ := Subtype.ext (Sym2.eq_swap)
        rwa [heq]⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => h rfl⟩ }
  left_inv G := by
    classical
    ext u v
    constructor
    · rintro ⟨_, h⟩
      simpa using h
    · intro h
      refine ⟨G.ne_of_adj h, ?_⟩
      simpa using h
  right_inv x := by
    classical
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      dsimp only [SimpleGraph.mem_edgeSet]
      cases hx : x ⟨s(u, v), he⟩ <;> simp [huv, hx]

private lemma degBool_graphEquivBool_u4 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    degBool_u4 (graphEquivBool n G) v = G.degree v := by
  classical
  unfold degBool_u4 SimpleGraph.degree
  symm
  refine Finset.card_bij
    (fun u hu => ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v u).mp hu))⟩) ?_ ?_ ?_
  · intro u hu
    have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v u⟩, ?_⟩
    simpa [graphEquivBool] using hadj
  · intro u1 hu1 u2 hu2 heq
    have h1 : s(v, u1) = s(v, u2) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v u2).mp hu2))
  · rintro ⟨e, he⟩ hmem
    have hv : v ∈ e := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
    have hge : e ∈ G.edgeSet := by
      have := (Finset.mem_filter.mp hmem).2
      simpa [graphEquivBool] using this
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeSet.mp hge
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact ⟨b, (SimpleGraph.mem_neighborFinset G v b).mpr hadj, Subtype.ext rfl⟩
      · exact ⟨a, (SimpleGraph.mem_neighborFinset G v a).mpr hadj.symm, Subtype.ext Sym2.eq_swap⟩


/- ### Part 4D: Symmetry, Log-Derivative, Vertex Conditioning, 1D & 2D Double Counting -/

private def minDegEvent_u4 (n k : ℕ) (x : EdgeIdx_u4 n → Bool) : Prop :=
  ∀ v : Fin n, k ≤ degBool_u4 x v

private instance (n k : ℕ) : DecidablePred (minDegEvent_u4 n k) := by
  intro x; unfold minDegEvent_u4; infer_instance

private def P_event_u4 (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x else 0

private def bdryCount_u4 (n k : ℕ) (v0 : Fin n) (x : EdgeIdx_u4 n → Bool) : ℕ :=
  (Finset.univ.filter (fun u : Fin n =>
    ∃ h : u ≠ v0, x ⟨s(u, v0), Sym2.mk_isDiag_iff.not.mpr h⟩ = true ∧ degBool_u4 x u = k)).card

private def permEdge_u4 {n : ℕ} (σ : Equiv.Perm (Fin n)) : EdgeIdx_u4 n ≃ EdgeIdx_u4 n where
  toFun e := ⟨Sym2.map σ e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at he ⊢
      exact fun h => he (σ.injective h)⟩
  invFun e := ⟨Sym2.map σ.symm e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at he ⊢
      exact fun h => he (σ.symm.injective h)⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map])
  right_inv e := Subtype.ext (by simp [Sym2.map_map])

private lemma degBool_comp_permEdge_u4 {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : EdgeIdx_u4 n → Bool) (v : Fin n) :
    degBool_u4 (x ∘ permEdge_u4 σ) v = degBool_u4 x (σ v) := by
  unfold degBool_u4
  refine Finset.card_bij (fun e _ => permEdge_u4 σ e) ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨hinc, hx⟩
    have hv : v ∈ e.1 := (Finset.mem_filter.mp hinc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hx⟩
    exact Sym2.mem_map.mpr ⟨v, hv, rfl⟩
  · intro e1 _ e2 _ h; exact (permEdge_u4 σ).injective h
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨hinc, hx⟩
    have hv : σ v ∈ e.1 := (Finset.mem_filter.mp hinc).2
    refine ⟨(permEdge_u4 σ).symm e, ?_, (permEdge_u4 σ).apply_symm_apply e⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have : v = σ.symm (σ v) := (σ.symm_apply_apply v).symm
      rw [this]; exact Sym2.mem_map.mpr ⟨σ v, hv, rfl⟩
    · simp only [Function.comp_apply, Equiv.apply_symm_apply]; exact hx

private lemma minDegEvent_comp_permEdge_u4 {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (x : EdgeIdx_u4 n → Bool) :
    minDegEvent_u4 n k (x ∘ permEdge_u4 σ) ↔ minDegEvent_u4 n k x := by
  unfold minDegEvent_u4
  simp_rw [degBool_comp_permEdge_u4]
  exact ⟨fun h v => by simpa using h (σ.symm v), fun h v => h (σ v)⟩

private lemma bernWeight_comp_permEdge_u4 {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : ℝ) (x : EdgeIdx_u4 n → Bool) :
    bernWeight_u4 p (x ∘ permEdge_u4 σ) = bernWeight_u4 p x := by
  unfold bernWeight_u4
  exact Fintype.prod_equiv (permEdge_u4 σ) _ _ (fun _ => rfl)

private lemma bdryCount_comp_permEdge_u4 {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (v0 : Fin n) (x : EdgeIdx_u4 n → Bool) :
    bdryCount_u4 n k v0 (x ∘ permEdge_u4 σ) = bdryCount_u4 n k (σ v0) x := by
  unfold bdryCount_u4
  refine Finset.card_bij (fun u _ => σ u) ?_ ?_ ?_
  · intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨hne, hx, hdeg⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective.ne hne, ?_, ?_⟩
    · simpa [permEdge_u4, Sym2.map_mk] using hx
    · rwa [degBool_comp_permEdge_u4] at hdeg
  · intro u1 _ u2 _ h; exact σ.injective h
  · intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨hne, hx, hdeg⟩
    refine ⟨σ.symm u, ?_, σ.apply_symm_apply u⟩
    have hne' : σ.symm u ≠ v0 := fun h => hne (by rw [← h, σ.apply_symm_apply])
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne', ?_, ?_⟩
    · simp only [Function.comp_apply, permEdge_u4, Equiv.coe_fn_mk, Sym2.map_mk,
        Equiv.apply_symm_apply]
      exact hx
    · rw [degBool_comp_permEdge_u4, σ.apply_symm_apply]; exact hdeg

private lemma vertex_symmetry_deg_u4 {n k : ℕ} (p : ℝ) (v1 v2 : Fin n) :
    (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x * (degBool_u4 x v1 : ℝ) else 0) =
    (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x * (degBool_u4 x v2 : ℝ) else 0) := by
  let σ := Equiv.swap v1 v2
  let eFun : (EdgeIdx_u4 n → Bool) ≃ (EdgeIdx_u4 n → Bool) :=
    Equiv.arrowCongr (permEdge_u4 σ).symm (Equiv.refl Bool)
  rw [← eFun.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have heq : eFun x = x ∘ permEdge_u4 σ := rfl
  simp only [heq, minDegEvent_comp_permEdge_u4, bernWeight_comp_permEdge_u4, degBool_comp_permEdge_u4, σ, Equiv.swap_apply_left]

private lemma vertex_symmetry_eq_k_u4 {n k : ℕ} (p : ℝ) (v1 v2 : Fin n) :
    (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x ∧ degBool_u4 x v1 = k then bernWeight_u4 p x else 0) =
    (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x ∧ degBool_u4 x v2 = k then bernWeight_u4 p x else 0) := by
  let σ := Equiv.swap v1 v2
  let eFun : (EdgeIdx_u4 n → Bool) ≃ (EdgeIdx_u4 n → Bool) :=
    Equiv.arrowCongr (permEdge_u4 σ).symm (Equiv.refl Bool)
  rw [← eFun.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have heq : eFun x = x ∘ permEdge_u4 σ := rfl
  simp only [heq, minDegEvent_comp_permEdge_u4, bernWeight_comp_permEdge_u4, degBool_comp_permEdge_u4, σ, Equiv.swap_apply_left]

private lemma vertex_symmetry_bdryCount_u4 {n k : ℕ} (p : ℝ) (v1 v2 : Fin n) :
    (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x * (bdryCount_u4 n k v1 x : ℝ) else 0) =
    (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x * (bdryCount_u4 n k v2 x : ℝ) else 0) := by
  let σ := Equiv.swap v1 v2
  let eFun : (EdgeIdx_u4 n → Bool) ≃ (EdgeIdx_u4 n → Bool) :=
    Equiv.arrowCongr (permEdge_u4 σ).symm (Equiv.refl Bool)
  rw [← eFun.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have heq : eFun x = x ∘ permEdge_u4 σ := rfl
  simp only [heq, minDegEvent_comp_permEdge_u4, bernWeight_comp_permEdge_u4, bdryCount_comp_permEdge_u4, σ, Equiv.swap_apply_left]

private lemma hasDerivAt_log_P_event_u4 {m k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hP_pos : 0 < P_event_u4 (2 * m) k p) (v0 : Fin (2 * m)) :
    HasDerivAt (fun q => Real.log (P_event_u4 (2 * m) k q))
      (((m : ℝ) / (p * (1 - p))) *
        (∑ x : EdgeIdx_u4 (2 * m) → Bool,
          if minDegEvent_u4 (2 * m) k x then
            bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) - ((2 * m - 1 : ℕ) : ℝ) * p)
          else 0) / P_event_u4 (2 * m) k p) p := by
  have hdP : HasDerivAt (fun q => P_event_u4 (2 * m) k q)
      (∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then
          bernWeight_u4 p x * (((edgeCountBool_u4 x : ℝ) - ((Fintype.card (EdgeIdx_u4 (2 * m)) : ℕ) : ℝ) * p) / (p * (1 - p)))
        else 0) p := by
    unfold P_event_u4
    refine HasDerivAt.fun_sum fun x _ => ?_
    by_cases hx : minDegEvent_u4 (2 * m) k x
    · simp only [hx, ite_true]
      exact hasDerivAt_bernWeight_u4 x hp0 hp1
    · simp only [hx, ite_false]
      exact hasDerivAt_const p 0
  refine (hdP.log hP_pos.ne').congr_deriv ?_
  have hcardN : (Fintype.card (EdgeIdx_u4 (2 * m)) : ℝ) = (m : ℝ) * ((2 * m - 1 : ℕ) : ℝ) := by
    rw [card_EdgeIdx_u4, Nat.choose_two_right]
    have heven : 2 ∣ 2 * m * (2 * m - 1) := dvd_mul_of_dvd_left (dvd_mul_right 2 m) _
    have hnat : 2 * m * (2 * m - 1) / 2 = m * (2 * m - 1) := by
      have : 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
      rw [this, Nat.mul_div_right _ (by norm_num)]
    rw [hnat]; push_cast; ring
  have hsum_deg : (∑ x : EdgeIdx_u4 (2 * m) → Bool,
      if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (edgeCountBool_u4 x : ℝ) else 0) =
      (m : ℝ) * (∑ x : EdgeIdx_u4 (2 * m) → Bool,
      if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (degBool_u4 x v0 : ℝ) else 0) := by
    have h2 : 2 * (∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (edgeCountBool_u4 x : ℝ) else 0) =
        ∑ v : Fin (2 * m), ∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (degBool_u4 x v : ℝ) else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : minDegEvent_u4 (2 * m) k x
      · simp only [hx, ite_true, ← Finset.mul_sum]
        have hhs : (∑ v : Fin (2 * m), (degBool_u4 x v : ℝ)) = 2 * (edgeCountBool_u4 x : ℝ) := by
          exact_mod_cast handshaking_bool_u4 x
        rw [hhs]; ring
      · simp [hx]
    have hsym : ∑ v : Fin (2 * m), ∑ x : EdgeIdx_u4 (2 * m) → Bool,
        (if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (degBool_u4 x v : ℝ) else 0) =
        (2 * m : ℝ) * ∑ x : EdgeIdx_u4 (2 * m) → Bool,
        (if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (degBool_u4 x v0 : ℝ) else 0) := by
      have hconst : ∀ v : Fin (2 * m),
          (∑ x : EdgeIdx_u4 (2 * m) → Bool, if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (degBool_u4 x v : ℝ) else 0) =
          (∑ x : EdgeIdx_u4 (2 * m) → Bool, if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (degBool_u4 x v0 : ℝ) else 0) :=
        fun v => vertex_symmetry_deg_u4 p v v0
      rw [Finset.sum_congr rfl fun v _ => hconst v, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    linarith
  have hnum : (∑ x : EdgeIdx_u4 (2 * m) → Bool,
      if minDegEvent_u4 (2 * m) k x then
        bernWeight_u4 p x * (((edgeCountBool_u4 x : ℝ) - ((Fintype.card (EdgeIdx_u4 (2 * m)) : ℕ) : ℝ) * p) / (p * (1 - p)))
      else 0) =
      ((m : ℝ) / (p * (1 - p))) *
      (∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then
          bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) - ((2 * m - 1 : ℕ) : ℝ) * p)
        else 0) := by
    have h1 : ∀ x : EdgeIdx_u4 (2 * m) → Bool,
        (if minDegEvent_u4 (2 * m) k x then
          bernWeight_u4 p x * (((edgeCountBool_u4 x : ℝ) - ((Fintype.card (EdgeIdx_u4 (2 * m)) : ℕ) : ℝ) * p) / (p * (1 - p)))
        else 0) =
        ((if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (edgeCountBool_u4 x : ℝ) else 0) -
         ((Fintype.card (EdgeIdx_u4 (2 * m)) : ℕ) : ℝ) * p * (if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x else 0)) / (p * (1 - p)) := by
      intro x; split_ifs <;> ring
    simp_rw [h1]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_deg, hcardN]
    have h2 : (∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then
          bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) - ((2 * m - 1 : ℕ) : ℝ) * p)
        else 0) =
        (∑ x : EdgeIdx_u4 (2 * m) → Bool, if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (degBool_u4 x v0 : ℝ) else 0) -
        ((2 * m - 1 : ℕ) : ℝ) * p * (∑ x : EdgeIdx_u4 (2 * m) → Bool, if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x else 0) := by
      have h3 : ∀ x : EdgeIdx_u4 (2 * m) → Bool,
          (if minDegEvent_u4 (2 * m) k x then
            bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) - ((2 * m - 1 : ℕ) : ℝ) * p)
          else 0) =
          (if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (degBool_u4 x v0 : ℝ) else 0) -
          ((2 * m - 1 : ℕ) : ℝ) * p * (if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x else 0) := by
        intro x; split_ifs <;> ring
      simp_rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h2]; ring
  rw [hnum]

private lemma double_counting_1D_u4 {n k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (u : Fin n) :
    (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x ∧ degBool_u4 x u = k then bernWeight_u4 p x else 0) *
      binomTail (n - 1) p k ≤
    P_event_u4 n k p * binomProb (n - 1) p k := by
  classical
  let s := incEdges_u4 n u
  let e : (EdgeIdx_u4 n → Bool) ≃ ((i : {a // a ∈ s}) → Bool) × ((i : {a // a ∉ s}) → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun fg a => if h : a ∈ s then fg.1 ⟨a, h⟩ else fg.2 ⟨a, h⟩
      left_inv := fun x => by ext a; by_cases h : a ∈ s <;> simp [h]
      right_inv := fun ⟨f, g⟩ => by ext ⟨a, ha⟩ <;> simp [ha] }
  have hbw : ∀ x : EdgeIdx_u4 n → Bool, bernWeight_u4 p x = bernWeight_u4 p (e x).1 * bernWeight_u4 p (e x).2 := by
    intro x; unfold bernWeight_u4
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ s)]
    congr 1
    · convert rfl; rfl
  have hdeg_eq : ∀ f g, degBool_u4 (e.symm (f, g)) u =
      (Finset.univ.filter (fun i : {a // a ∈ s} => f i = true)).card := by
    intro f g
    unfold degBool_u4
    refine Finset.card_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
    · intro a ha
      have ha1 : a ∈ s := (Finset.mem_filter.mp ha).1
      have ha2 : e.symm (f, g) a = true := (Finset.mem_filter.mp ha).2
      simp only [e, Equiv.coe_fn_symm_mk, ha1, ↓reduceDIte] at ha2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩
    · intro a1 _ a2 _ h; exact congrArg Subtype.val h
    · intro ⟨a, ha⟩ h
      refine ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩, rfl⟩
      simp only [e, Equiv.coe_fn_symm_mk, ha, ↓reduceDIte]
      exact (Finset.mem_filter.mp h).2
  have hcard_s : Fintype.card {a // a ∈ s} = n - 1 := by
    rw [Fintype.card_coe]; exact card_incEdges_u4 n u
  have hslice : ∀ g : {a // a ∉ s} → Bool,
      (∑ f : {a // a ∈ s} → Bool,
        if minDegEvent_u4 n k (e.symm (f, g)) ∧
           (Finset.univ.filter (fun i => f i = true)).card = k then bernWeight_u4 p f else 0) *
        binomTail (n - 1) p k ≤
      (∑ f : {a // a ∈ s} → Bool,
        if minDegEvent_u4 n k (e.symm (f, g)) then bernWeight_u4 p f else 0) *
        binomProb (n - 1) p k := by
    intro g
    rw [← hcard_s]
    refine lym_slice_bound_u4 hp0 hp1 k (fun f => minDegEvent_u4 n k (e.symm (f, g))) ?_ ?_
    · intro f1 f2 hf hmin v
      refine le_trans (hmin v) ?_
      unfold degBool_u4
      refine Finset.card_le_card fun a ha => ?_
      rcases Finset.mem_filter.mp ha with ⟨ha1, ha2⟩
      refine Finset.mem_filter.mpr ⟨ha1, ?_⟩
      dsimp only [e, Equiv.coe_fn_symm_mk] at ha2 ⊢
      by_cases hmem : a ∈ s
      · simp only [hmem, ↓reduceDIte] at ha2 ⊢
        exact Bool.eq_true_of_true_le (ha2 ▸ hf ⟨a, hmem⟩)
      · simp only [hmem, ↓reduceDIte] at ha2 ⊢
        exact ha2
    · intro f hmin
      rw [← hdeg_eq f g]
      exact hmin u
  have hrew1 : (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x ∧ degBool_u4 x u = k then bernWeight_u4 p x else 0) =
      ∑ g : {a // a ∉ s} → Bool, bernWeight_u4 p g *
        (∑ f : {a // a ∈ s} → Bool,
          if minDegEvent_u4 n k (e.symm (f, g)) ∧
             (Finset.univ.filter (fun i => f i = true)).card = k then bernWeight_u4 p f else 0) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hbw' := hbw (e.symm (f, g))
    rw [e.apply_symm_apply] at hbw'
    rw [hbw', hdeg_eq f g]
    split_ifs <;> ring
  have hrew2 : P_event_u4 n k p =
      ∑ g : {a // a ∉ s} → Bool, bernWeight_u4 p g *
        (∑ f : {a // a ∈ s} → Bool,
          if minDegEvent_u4 n k (e.symm (f, g)) then bernWeight_u4 p f else 0) := by
    unfold P_event_u4
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hbw' := hbw (e.symm (f, g))
    rw [e.apply_symm_apply] at hbw'
    rw [hbw']
    split_ifs <;> ring
  rw [hrew1, hrew2, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ => ?_
  have hmul := mul_le_mul_of_nonneg_left (hslice g) (bernWeight_nonneg_u4 hp0.le hp1.le g)
  linarith

private lemma first_moment_bdryCount_u4 {n k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v0 : Fin n) :
    (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x * (bdryCount_u4 n k v0 x : ℝ) else 0) *
      binomTail (n - 1) p k ≤
    (k : ℝ) * P_event_u4 n k p * binomProb (n - 1) p k := by
  have hsum_bdry : ∀ x : EdgeIdx_u4 n → Bool,
      ∑ v : Fin n, bdryCount_u4 n k v x = k * (Finset.univ.filter (fun u : Fin n => degBool_u4 x u = k)).card := by
    intro x
    have h1 : ∀ v : Fin n, bdryCount_u4 n k v x =
        ∑ u : Fin n, if ∃ h : u ≠ v, x ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true ∧ degBool_u4 x u = k then 1 else 0 := by
      intro v; unfold bdryCount_u4; rw [Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ u : Fin n,
        (∑ v : Fin n, if ∃ h : u ≠ v, x ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true ∧ degBool_u4 x u = k then 1 else 0) =
        if degBool_u4 x u = k then k else 0 := by
      intro u
      by_cases hdu : degBool_u4 x u = k
      · rw [if_pos hdu, ← hdu]
        unfold degBool_u4
        rw [← Finset.card_filter]
        refine Finset.card_bij
          (fun v hv => ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr (Finset.mem_filter.mp hv).2.1⟩) ?_ ?_ ?_
        · intro v hv
          rcases (Finset.mem_filter.mp hv).2 with ⟨hne, hx, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left u v⟩, hx⟩
        · intro v1 hv1 v2 hv2 heq
          have h1 : s(u, v1) = s(u, v2) := congrArg Subtype.val heq
          rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (Finset.mem_filter.mp hv2).2.1
        · rintro ⟨e, he⟩ hmem
          have hu : u ∈ e := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
          have hx : x ⟨e, he⟩ = true := (Finset.mem_filter.mp hmem).2
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he
            rw [Sym2.mem_iff] at hu
            rcases hu with rfl | rfl
            · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hx, rfl⟩, Subtype.ext rfl⟩
            · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm, ?_, rfl⟩, Subtype.ext Sym2.eq_swap⟩
              have heq : (⟨s(u, a), Sym2.mk_isDiag_iff.not.mpr hab.symm⟩ : EdgeIdx_u4 n) = ⟨s(a, u), he⟩ :=
                Subtype.ext Sym2.eq_swap
              rwa [heq]
      · rw [if_neg hdu]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [if_neg]; rintro ⟨_, _, h⟩; exact hdu h
    simp_rw [h2]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hE_eq : (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x * (bdryCount_u4 n k v0 x : ℝ) else 0) =
      (k : ℝ) * (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x ∧ degBool_u4 x v0 = k then bernWeight_u4 p x else 0) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := Fin.pos v0
      exact_mod_cast this
    suffices hmul : (n : ℝ) * (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x * (bdryCount_u4 n k v0 x : ℝ) else 0) =
        (n : ℝ) * ((k : ℝ) * (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x ∧ degBool_u4 x v0 = k then bernWeight_u4 p x else 0)) by
      exact mul_left_cancel₀ hn_pos.ne' hmul
    have hlhs : (n : ℝ) * (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x * (bdryCount_u4 n k v0 x : ℝ) else 0) =
        ∑ v : Fin n, ∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x * (bdryCount_u4 n k v x : ℝ) else 0 := by
      rw [Finset.sum_congr rfl fun v _ => vertex_symmetry_bdryCount_u4 p v v0, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrhs : (n : ℝ) * ((k : ℝ) * (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x ∧ degBool_u4 x v0 = k then bernWeight_u4 p x else 0)) =
        (k : ℝ) * ∑ u : Fin n, ∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x ∧ degBool_u4 x u = k then bernWeight_u4 p x else 0 := by
      rw [Finset.sum_congr rfl fun u _ => vertex_symmetry_eq_k_u4 p u v0, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hlhs, hrhs, Finset.sum_comm]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun u x => if minDegEvent_u4 n k x ∧ degBool_u4 x u = k then bernWeight_u4 p x else 0)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : minDegEvent_u4 n k x
    · simp only [hx, true_and, ite_true, ← Finset.mul_sum]
      have hsb : (∑ v : Fin n, (bdryCount_u4 n k v x : ℝ)) =
          (k : ℝ) * ((Finset.univ.filter (fun u : Fin n => degBool_u4 x u = k)).card : ℝ) := by
        exact_mod_cast hsum_bdry x
      rw [hsb, Finset.card_filter, Nat.cast_sum]
      have h3 : (∑ u : Fin n, if degBool_u4 x u = k then bernWeight_u4 p x else 0) =
          bernWeight_u4 p x * ∑ u : Fin n, if degBool_u4 x u = k then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      rw [h3]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; ring
    · simp [hx]
  rw [hE_eq, mul_assoc]
  have h1d := double_counting_1D_u4 (n := n) (k := k) hp0 hp1 v0
  have hmul := mul_le_mul_of_nonneg_left h1d (Nat.cast_nonneg k)
  linarith


/- ### Part 4E: Vertex Conditioning & 2D Double Counting -/

private lemma binom_telescoping_s4_u4 (n : ℕ) (p : ℝ) (k : ℕ) :
    ∑ j ∈ (Finset.range (n + 1)).filter (k ≤ ·), ((j : ℝ) - n * p) * binomProb n p j =
      (k : ℝ) * (1 - p) * binomProb n p k := by
  let f : ℕ → ℝ := fun j => (j : ℝ) * (1 - p) * binomProb n p j
  have hstep : ∀ j ∈ Finset.range (n + 1),
      ((j : ℝ) - n * p) * binomProb n p j = f j - f (j + 1) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : ((j : ℝ) - n * p) * binomProb n p j =
        (j : ℝ) * (1 - p) * binomProb n p j - ((n - j : ℕ) : ℝ) * p * binomProb n p j := by
      rw [Nat.cast_sub hjn]; ring
    rw [h1]; dsimp only [f]; congr 1
    by_cases hlt : j < n
    · have hch : (n - j) * n.choose j = (j + 1) * n.choose (j + 1) := by
        have := Nat.choose_succ_right_eq n j; linarith
      have hchR : ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) = ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) := by
        exact_mod_cast hch
      have hpow1 : p * p ^ j = p ^ (j + 1) := by rw [pow_succ, mul_comm]
      have hpow2 : (1 - p) ^ (n - j) = (1 - p) * (1 - p) ^ (n - (j + 1)) := by
        have hsub : n - j = (n - (j + 1)) + 1 := by omega
        rw [hsub, pow_succ, mul_comm]
      unfold binomProb
      calc ((n - j : ℕ) : ℝ) * p * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j))
          = (((n - j : ℕ) : ℝ) * (n.choose j : ℝ)) * (p * p ^ j) * (1 - p) ^ (n - j) := by ring
        _ = (((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ)) * p ^ (j + 1) * ((1 - p) * (1 - p) ^ (n - (j + 1))) := by
            rw [hchR, hpow1, hpow2]
        _ = ((j + 1 : ℕ) : ℝ) * (1 - p) * ((n.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1))) := by ring
    · have hjeq : j = n := by omega
      subst hjeq; simp [binomProb]
  by_cases hkn : k ≤ n
  · have hfilt : (Finset.range (n + 1)).filter (k ≤ ·) = Finset.Ico k (n + 1) := by
      ext j; simp [Finset.mem_Ico]; omega
    rw [hfilt]
    have hsum : ∑ j ∈ Finset.Ico k (n + 1), ((j : ℝ) - n * p) * binomProb n p j =
        ∑ j ∈ Finset.Ico k (n + 1), (f j - f (j + 1)) :=
      Finset.sum_congr rfl fun j hj => hstep j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
    have htel : ∀ b, k ≤ b → ∑ j ∈ Finset.Ico k b, (f j - f (j + 1)) = f k - f b := by
      intro b hb
      induction b, hb using Nat.le_induction with
      | base => simp
      | succ b hb ih => rw [Finset.sum_Ico_succ_top hb, ih]; ring
    rw [hsum, htel (n + 1) (by omega)]
    have hfn : f (n + 1) = 0 := by simp [f, binomProb]
    rw [hfn, sub_zero]
  · have hemp : (Finset.range (n + 1)).filter (k ≤ ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j hj; simp only [Finset.mem_range] at hj; omega
    rw [hemp, Finset.sum_empty]
    simp [binomProb, Nat.choose_eq_zero_of_lt (by omega : n < k)]

private lemma bernWeight_card_exact_u4 {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) (j : ℕ) :
    (∑ x : α → Bool, if (Finset.univ.filter (fun i => x i = true)).card = j then bernWeight_u4 p x else 0) =
      binomProb (Fintype.card α) p j := by
  classical
  rw [← Finset.sum_filter]
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : α → Bool =>
      (Finset.univ.filter (fun i => x i = true)).card = j),
      bernWeight_u4 p x = p ^ j * (1 - p) ^ (Fintype.card α - j) := by
    intro x hx; rw [bernWeight_eq_pow_u4, (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcnt : (Finset.univ.filter (fun x : α → Bool =>
      (Finset.univ.filter (fun i => x i = true)).card = j)).card = (Fintype.card α).choose j := by
    have hbij : (Finset.univ.filter (fun x : α → Bool =>
        (Finset.univ.filter (fun i => x i = true)).card = j)).card =
        (Finset.powersetCard j (Finset.univ : Finset α)).card := by
      refine Finset.card_bij (fun x _ => Finset.univ.filter (fun i => x i = true)) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x1 _ x2 _ h
        ext i
        have hi : i ∈ Finset.univ.filter (fun i => x1 i = true) ↔
            i ∈ Finset.univ.filter (fun i => x2 i = true) := by rw [h]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : x1 i <;> cases h2 : x2 i <;> simp_all
      · intro A hA
        refine ⟨fun i => decide (i ∈ A), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          convert (Finset.mem_powersetCard.mp hA).2; ext i; simp
        · ext i; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ]
  rw [hcnt]; unfold binomProb; ring

private lemma bernWeight_tail_exact_u4 {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) (k : ℕ) :
    (∑ x : α → Bool, if k ≤ (Finset.univ.filter (fun i => x i = true)).card then bernWeight_u4 p x else 0) =
      binomTail (Fintype.card α) p k := by
  unfold binomTail
  simp_rw [← bernWeight_card_exact_u4 (α := α) p]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hle : (Finset.univ.filter (fun i => x i = true)).card ≤ Fintype.card α := Finset.card_filter_le _ _
  by_cases hk : k ≤ (Finset.univ.filter (fun i => x i = true)).card
  · rw [if_pos hk, Finset.sum_ite_eq, if_pos]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hk⟩
  · rw [if_neg hk, Finset.sum_ite_eq, if_neg]; simp [hk]

private lemma bernWeight_excess_exact_u4 {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) (k : ℕ) :
    (∑ x : α → Bool,
      if k ≤ (Finset.univ.filter (fun i => x i = true)).card then
        bernWeight_u4 p x * (((Finset.univ.filter (fun i => x i = true)).card : ℝ) - (Fintype.card α : ℝ) * p)
      else 0) =
    (k : ℝ) * (1 - p) * binomProb (Fintype.card α) p k := by
  rw [← binom_telescoping_s4_u4 (Fintype.card α) p k]
  simp_rw [← bernWeight_card_exact_u4 (α := α) p, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hle : (Finset.univ.filter (fun i => x i = true)).card ≤ Fintype.card α := Finset.card_filter_le _ _
  have hrew : (∑ j ∈ (Finset.range (Fintype.card α + 1)).filter (k ≤ ·),
      ((j : ℝ) - (Fintype.card α : ℝ) * p) *
        if (Finset.univ.filter (fun i => x i = true)).card = j then bernWeight_u4 p x else 0) =
      ∑ j ∈ (Finset.range (Fintype.card α + 1)).filter (k ≤ ·),
      if (Finset.univ.filter (fun i => x i = true)).card = j then
        bernWeight_u4 p x * (((Finset.univ.filter (fun i => x i = true)).card : ℝ) - (Fintype.card α : ℝ) * p)
      else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [h]; ring
    · ring
  rw [hrew, Finset.sum_ite_eq]
  by_cases hk : k ≤ (Finset.univ.filter (fun i => x i = true)).card
  · rw [if_pos hk, if_pos]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hk⟩
  · rw [if_neg hk, if_neg]; simp [hk]

private lemma bernWeight_forced_subset_u4 {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S : Finset α) (k : ℕ) :
    (∑ f : α → Bool,
      if (∀ a ∈ S, f a = true) ∧ k ≤ (Finset.univ.filter (fun a => f a = true)).card then
        bernWeight_u4 p f * (((Finset.univ.filter (fun a => f a = true)).card : ℝ) - (Fintype.card α : ℝ) * p)
      else 0) =
    (∑ f : α → Bool,
      if (∀ a ∈ S, f a = true) ∧ k ≤ (Finset.univ.filter (fun a => f a = true)).card then
        bernWeight_u4 p f
      else 0) *
    ((1 - p) * (S.card : ℝ) +
      ((k - S.card : ℕ) : ℝ) * (1 - p) *
        binomProb (Fintype.card α - S.card) p (k - S.card) /
        binomTail (Fintype.card α - S.card) p (k - S.card)) := by
  classical
  let e : (α → Bool) ≃ ((a : {i // i ∈ S}) → Bool) × ((a : {i // i ∉ S}) → Bool) :=
    { toFun := fun f => (fun a => f a.1, fun a => f a.1)
      invFun := fun uv i => if h : i ∈ S then uv.1 ⟨i, h⟩ else uv.2 ⟨i, h⟩
      left_inv := fun f => by ext i; by_cases h : i ∈ S <;> simp [h]
      right_inv := fun ⟨u, v⟩ => by ext ⟨i, hi⟩ <;> simp [hi] }
  have hbw : ∀ f : α → Bool, bernWeight_u4 p f = bernWeight_u4 p (e f).1 * bernWeight_u4 p (e f).2 := by
    intro f; unfold bernWeight_u4
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ S)]
    congr 1; · convert rfl; rfl
  have hcard_S : Fintype.card {i // i ∈ S} = S.card := Fintype.card_coe S
  have hcard_Sc : Fintype.card {i // i ∉ S} = Fintype.card α - S.card := by
    have h1 := Fintype.card_subtype_compl (· ∈ S)
    rw [Fintype.card_coe] at h1; exact h1
  have hcard_split : ∀ (u : {i // i ∈ S} → Bool) (v : {i // i ∉ S} → Bool),
      (∀ a : {i // i ∈ S}, u a = true) →
      (Finset.univ.filter (fun i : α => e.symm (u, v) i = true)).card =
        S.card + (Finset.univ.filter (fun a : {i // i ∉ S} => v a = true)).card := by
    intro u v hu
    have h1 := Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter (fun i : α => e.symm (u, v) i = true))
      (p := (· ∈ S)) (f := fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
    have hA : (Finset.univ.filter (fun i : α => e.symm (u, v) i = true)).filter (· ∈ S) = S := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro hi; refine ⟨?_, hi⟩; simp [e, hi, hu ⟨i, hi⟩]
    have hB : ((Finset.univ.filter (fun i : α => e.symm (u, v) i = true)).filter (· ∉ S)).card =
        (Finset.univ.filter (fun a : {i // i ∉ S} => v a = true)).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro i hi
        have hni : i ∉ S := (Finset.mem_filter.mp hi).2
        have ht : e.symm (u, v) i = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        simp only [e, Equiv.coe_fn_symm_mk, hni, ↓reduceDIte] at ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
      · intro i1 _ i2 _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩, rfl⟩
        simp only [e, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte]; exact (Finset.mem_filter.mp h).2
    rw [hA, hB] at h1; omega
  have hall_true : ∀ u : {i // i ∈ S} → Bool,
      (∀ a : {i // i ∈ S}, u a = true) ↔ u = fun _ => true := by
    intro u; constructor
    · intro h; ext a; exact h a
    · rintro rfl _; rfl
  have hbw_all : bernWeight_u4 p (fun _ : {i // i ∈ S} => true) = p ^ S.card := by
    unfold bernWeight_u4; simp
  have hsum_denom : (∑ f : α → Bool,
      if (∀ a ∈ S, f a = true) ∧ k ≤ (Finset.univ.filter (fun a => f a = true)).card then
        bernWeight_u4 p f
      else 0) = p ^ S.card * binomTail (Fintype.card α - S.card) p (k - S.card) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have h1 : ∀ u : {i // i ∈ S} → Bool,
        (∑ v : {i // i ∉ S} → Bool,
          if (∀ a ∈ S, e.symm (u, v) a = true) ∧
             k ≤ (Finset.univ.filter (fun a => e.symm (u, v) a = true)).card then
            bernWeight_u4 p (e.symm (u, v))
          else 0) =
        if u = fun _ => true then
          p ^ S.card * binomTail (Fintype.card α - S.card) p (k - S.card)
        else 0 := by
      intro u
      by_cases hu : u = fun _ => true
      · subst hu
        rw [if_pos rfl, ← hcard_Sc, ← bernWeight_tail_exact_u4 (α := {i // i ∉ S}) p (k - S.card), Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hbw' := hbw (e.symm (fun _ => true, v))
        rw [e.apply_symm_apply] at hbw'
        have hall : ∀ a ∈ S, e.symm (fun _ => true, v) a = true := fun a ha => by simp [e, ha]
        have hcs := hcard_split (fun _ => true) v (fun _ => rfl)
        have hiff : k ≤ S.card + (Finset.univ.filter (fun a : {i // i ∉ S} => v a = true)).card ↔
            k - S.card ≤ (Finset.univ.filter (fun a : {i // i ∉ S} => v a = true)).card := by omega
        rw [hbw', hbw_all, hcs]
        by_cases hk' : k - S.card ≤ (Finset.univ.filter (fun a : {i // i ∉ S} => v a = true)).card
        · rw [if_pos ⟨hall, hiff.mpr hk'⟩, if_pos hk']
        · rw [if_neg (fun h => hk' (hiff.mp h.2)), if_neg hk', mul_zero]
      · rw [if_neg hu]
        refine Finset.sum_eq_zero fun v _ => ?_
        have hnot : ¬ (∀ a ∈ S, e.symm (u, v) a = true) := by
          intro h; apply hu; ext ⟨a, ha⟩; simpa [e, ha] using h a ha
        simp [hnot]
    simp_rw [h1]
    simp
  have hsum_num : (∑ f : α → Bool,
      if (∀ a ∈ S, f a = true) ∧ k ≤ (Finset.univ.filter (fun a => f a = true)).card then
        bernWeight_u4 p f * (((Finset.univ.filter (fun a => f a = true)).card : ℝ) - (Fintype.card α : ℝ) * p)
      else 0) =
      p ^ S.card * ((1 - p) * (S.card : ℝ) * binomTail (Fintype.card α - S.card) p (k - S.card) +
        ((k - S.card : ℕ) : ℝ) * (1 - p) * binomProb (Fintype.card α - S.card) p (k - S.card)) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have h1 : ∀ u : {i // i ∈ S} → Bool,
        (∑ v : {i // i ∉ S} → Bool,
          if (∀ a ∈ S, e.symm (u, v) a = true) ∧
             k ≤ (Finset.univ.filter (fun a => e.symm (u, v) a = true)).card then
            bernWeight_u4 p (e.symm (u, v)) *
              (((Finset.univ.filter (fun a => e.symm (u, v) a = true)).card : ℝ) - (Fintype.card α : ℝ) * p)
          else 0) =
        if u = fun _ => true then
          p ^ S.card * ((1 - p) * (S.card : ℝ) * binomTail (Fintype.card α - S.card) p (k - S.card) +
            ((k - S.card : ℕ) : ℝ) * (1 - p) * binomProb (Fintype.card α - S.card) p (k - S.card))
        else 0 := by
      intro u
      by_cases hu : u = fun _ => true
      · subst hu
        rw [if_pos rfl, ← hcard_Sc, ← bernWeight_tail_exact_u4 (α := {i // i ∉ S}) p (k - S.card),
          ← bernWeight_excess_exact_u4 (α := {i // i ∉ S}) p (k - S.card), mul_add,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hbw' := hbw (e.symm (fun _ => true, v))
        rw [e.apply_symm_apply] at hbw'
        have hall : ∀ a ∈ S, e.symm (fun _ => true, v) a = true := fun a ha => by simp [e, ha]
        have hcs := hcard_split (fun _ => true) v (fun _ => rfl)
        have hiff : k ≤ S.card + (Finset.univ.filter (fun a : {i // i ∉ S} => v a = true)).card ↔
            k - S.card ≤ (Finset.univ.filter (fun a : {i // i ∉ S} => v a = true)).card := by omega
        have hS_le : S.card ≤ Fintype.card α := Finset.card_le_univ S
        have hcardR : (Fintype.card α : ℝ) = (S.card : ℝ) + (Fintype.card {i // i ∉ S} : ℝ) := by
          rw [hcard_Sc, Nat.cast_sub hS_le]; ring
        rw [hbw', hbw_all, hcs, hcardR]
        by_cases hk' : k - S.card ≤ (Finset.univ.filter (fun a : {i // i ∉ S} => v a = true)).card
        · rw [if_pos ⟨hall, hiff.mpr hk'⟩, if_pos hk', if_pos hk']; push_cast; ring
        · rw [if_neg (fun h => hk' (hiff.mp h.2)), if_neg hk', if_neg hk']; ring
      · rw [if_neg hu]
        refine Finset.sum_eq_zero fun v _ => ?_
        have hnot : ¬ (∀ a ∈ S, e.symm (u, v) a = true) := by
          intro h; apply hu; ext ⟨a, ha⟩; simpa [e, ha] using h a ha
        simp [hnot]
    simp_rw [h1]
    simp
  rw [hsum_num, hsum_denom]
  by_cases hkn : k - S.card ≤ Fintype.card α - S.card
  · have htail_pos : 0 < binomTail (Fintype.card α - S.card) p (k - S.card) := by
      unfold binomTail
      refine lt_of_lt_of_le (show 0 < binomProb (Fintype.card α - S.card) p (k - S.card) by
        unfold binomProb
        have hch : 0 < (Fintype.card α - S.card).choose (k - S.card) := Nat.choose_pos hkn
        have h1p : 0 < 1 - p := by linarith
        positivity) ?_
      refine Finset.single_le_sum (fun j _ => by
        unfold binomProb
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)) (pow_nonneg (by linarith) _)) ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), le_refl _⟩
    field_simp [htail_pos.ne']
  · have htail0 : binomTail (Fintype.card α - S.card) p (k - S.card) = 0 := by
      unfold binomTail
      have hemp : (Finset.range (Fintype.card α - S.card + 1)).filter (k - S.card ≤ ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j hj; simp only [Finset.mem_range] at hj; omega
      rw [hemp, Finset.sum_empty]
    have hprob0 : binomProb (Fintype.card α - S.card) p (k - S.card) = 0 := by
      unfold binomProb; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [htail0, hprob0]; ring

private lemma vertex_conditioning_identity_u4 {n k : ℕ} (hk1 : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (v0 : Fin n) :
    (∑ x : EdgeIdx_u4 n → Bool,
      if minDegEvent_u4 n k x then bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) - ((n - 1 : ℕ) : ℝ) * p) else 0) =
    (∑ x : EdgeIdx_u4 n → Bool,
      if minDegEvent_u4 n k x then
        bernWeight_u4 p x *
          ((1 - p) * (bdryCount_u4 n k v0 x : ℝ) +
            ((k - bdryCount_u4 n k v0 x : ℕ) : ℝ) * (1 - p) *
              binomProb (n - 1 - bdryCount_u4 n k v0 x) p (k - bdryCount_u4 n k v0 x) /
              binomTail (n - 1 - bdryCount_u4 n k v0 x) p (k - bdryCount_u4 n k v0 x))
      else 0) := by
  classical
  let s := incEdges_u4 n v0
  let e : (EdgeIdx_u4 n → Bool) ≃ ((i : {a // a ∈ s}) → Bool) × ((i : {a // a ∉ s}) → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun fg a => if h : a ∈ s then fg.1 ⟨a, h⟩ else fg.2 ⟨a, h⟩
      left_inv := fun x => by ext a; by_cases h : a ∈ s <;> simp [h]
      right_inv := fun ⟨f, g⟩ => by ext ⟨a, ha⟩ <;> simp [ha] }
  have hbw : ∀ x : EdgeIdx_u4 n → Bool, bernWeight_u4 p x = bernWeight_u4 p (e x).1 * bernWeight_u4 p (e x).2 := by
    intro x; unfold bernWeight_u4
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ s)]
    congr 1; · convert rfl; rfl
  have hcard_s : Fintype.card {a // a ∈ s} = n - 1 := by
    rw [Fintype.card_coe]; exact card_incEdges_u4 n v0
  have hdeg_v0 : ∀ f g, degBool_u4 (e.symm (f, g)) v0 =
      (Finset.univ.filter (fun i : {a // a ∈ s} => f i = true)).card := by
    intro f g; unfold degBool_u4
    refine Finset.card_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
    · intro a ha
      have ha1 : a ∈ s := (Finset.mem_filter.mp ha).1
      have ha2 : e.symm (f, g) a = true := (Finset.mem_filter.mp ha).2
      simp only [e, Equiv.coe_fn_symm_mk, ha1, ↓reduceDIte] at ha2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩
    · intro a1 _ a2 _ h; exact congrArg Subtype.val h
    · intro ⟨a, ha⟩ h
      refine ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩, rfl⟩
      simp only [e, Equiv.coe_fn_symm_mk, ha, ↓reduceDIte]; exact (Finset.mem_filter.mp h).2
  let degH : ({a // a ∉ s} → Bool) → Fin n → ℕ := fun g u =>
    ((incEdges_u4 n u).filter (fun a => ∃ h : a ∉ s, g ⟨a, h⟩ = true)).card
  have hdeg_other : ∀ f g (u : Fin n) (huv : u ≠ v0),
      degBool_u4 (e.symm (f, g)) u =
        degH g u + (if f ⟨⟨s(u, v0), Sym2.mk_isDiag_iff.not.mpr huv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right u v0⟩⟩ = true then 1 else 0) := by
    intro f g u huv
    let euv : EdgeIdx_u4 n := ⟨s(u, v0), Sym2.mk_isDiag_iff.not.mpr huv⟩
    have heuv_s : euv ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right u v0⟩
    have heuv_u : euv ∈ incEdges_u4 n u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left u v0⟩
    have huniq_s : ∀ a ∈ incEdges_u4 n u, a ∈ s ↔ a = euv := by
      intro a ha
      constructor
      · intro has
        have hu : u ∈ a.1 := (Finset.mem_filter.mp ha).2
        have hv : v0 ∈ a.1 := (Finset.mem_filter.mp has).2
        rcases a with ⟨ae, hae⟩
        induction ae using Sym2.ind with
        | _ x y =>
          rw [Sym2.mem_iff] at hu hv
          apply Subtype.ext
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl huv
      · rintro rfl; exact heuv_s
    unfold degBool_u4
    rw [Finset.card_filter, ← Finset.add_sum_erase _ _ heuv_u, add_comm]
    congr 1
    · unfold degH
      rw [Finset.card_filter, ← Finset.add_sum_erase _ _ heuv_u]
      have h0 : (if ∃ h : euv ∉ s, g ⟨euv, h⟩ = true then (1 : ℕ) else 0) = 0 := by simp [heuv_s]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ euv := (Finset.mem_erase.mp ha).1
      have hau : a ∈ incEdges_u4 n u := (Finset.mem_erase.mp ha).2
      have hns : a ∉ s := fun has => hne ((huniq_s a hau).mp has)
      simp [e, hns]
    · simp [e, heuv_s]; rfl
  let S_edges : ({a // a ∉ s} → Bool) → Finset {a // a ∈ s} := fun g =>
    Finset.univ.filter (fun a : {a // a ∈ s} => ∃ u : Fin n, u ≠ v0 ∧ u ∈ a.1.1 ∧ degH g u = k - 1)
  let ValidH : ({a // a ∉ s} → Bool) → Prop := fun g => ∀ u : Fin n, u ≠ v0 → k - 1 ≤ degH g u
  have hmin_iff : ∀ f g, minDegEvent_u4 n k (e.symm (f, g)) ↔
      ValidH g ∧ (∀ a ∈ S_edges g, f a = true) ∧
      k ≤ (Finset.univ.filter (fun i : {a // a ∈ s} => f i = true)).card := by
    intro f g
    constructor
    · intro hmin
      refine ⟨?_, ?_, ?_⟩
      · intro u huv
        have h1 := hmin u
        rw [hdeg_other f g u huv] at h1
        split_ifs at h1 <;> omega
      · intro a ha
        rcases (Finset.mem_filter.mp ha).2 with ⟨u, huv, hua, hdu⟩
        have h1 := hmin u
        rw [hdeg_other f g u huv] at h1
        have ha_eq : a = ⟨⟨s(u, v0), Sym2.mk_isDiag_iff.not.mpr huv⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right u v0⟩⟩ := by
          apply Subtype.ext; apply Subtype.ext
          have hv : v0 ∈ a.1.1 := (Finset.mem_filter.mp a.2).2
          rcases a with ⟨⟨ae, hae⟩, _⟩
          induction ae using Sym2.ind with
          | _ x y =>
            rw [Sym2.mem_iff] at hua hv
            rcases hua with rfl | rfl <;> rcases hv with rfl | rfl
            · exact absurd rfl huv
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl huv
        rw [ha_eq]
        by_contra hf
        simp only [hf, ite_false, add_zero] at h1
        omega
      · rw [← hdeg_v0 f g]; exact hmin v0
    · rintro ⟨hV, hS, hk⟩ v
      by_cases hv : v = v0
      · subst hv; rw [hdeg_v0 f g]; exact hk
      · rw [hdeg_other f g v hv]
        have hge := hV v hv
        by_cases heq : degH g v = k - 1
        · have hmem : ⟨⟨s(v, v0), Sym2.mk_isDiag_iff.not.mpr hv⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right v v0⟩⟩ ∈ S_edges g :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, Sym2.mem_mk_left v v0, heq⟩
          rw [if_pos (hS _ hmem)]; omega
        · omega
  have hbdry_eq : ∀ f g, minDegEvent_u4 n k (e.symm (f, g)) →
      bdryCount_u4 n k v0 (e.symm (f, g)) = (S_edges g).card := by
    intro f g hmin
    unfold bdryCount_u4
    refine Finset.card_bij
      (fun u hu => ⟨⟨s(u, v0), Sym2.mk_isDiag_iff.not.mpr (Finset.mem_filter.mp hu).2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right u v0⟩⟩) ?_ ?_ ?_
    · intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨huv, hx, hdu⟩
      have hf : f ⟨⟨s(u, v0), Sym2.mk_isDiag_iff.not.mpr huv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right u v0⟩⟩ = true := by
        have hmem : (⟨s(u, v0), Sym2.mk_isDiag_iff.not.mpr huv⟩ : EdgeIdx_u4 n) ∈ s :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right u v0⟩
        simpa only [e, Equiv.coe_fn_symm_mk, hmem, ↓reduceDIte] using hx
      rw [hdeg_other f g u huv, if_pos hf] at hdu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huv, Sym2.mem_mk_left u v0, by omega⟩
    · intro u1 hu1 u2 hu2 heq
      have h1 : s(u1, v0) = s(u2, v0) := congrArg (fun a : {a // a ∈ s} => a.1.1) heq
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (Finset.mem_filter.mp hu1).2.1
    · intro a ha
      rcases (Finset.mem_filter.mp ha).2 with ⟨u, huv, hua, hdu⟩
      have ha_eq : a = ⟨⟨s(u, v0), Sym2.mk_isDiag_iff.not.mpr huv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right u v0⟩⟩ := by
        apply Subtype.ext; apply Subtype.ext
        have hv : v0 ∈ a.1.1 := (Finset.mem_filter.mp a.2).2
        rcases a with ⟨⟨ae, hae⟩, _⟩
        induction ae using Sym2.ind with
        | _ x y =>
          rw [Sym2.mem_iff] at hua hv
          rcases hua with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl huv
      have hf : f a = true := ((hmin_iff f g).mp hmin).2.1 a ha
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, ?_, ?_⟩, ha_eq.symm⟩
      · rw [ha_eq] at hf
        have hmem : (⟨s(u, v0), Sym2.mk_isDiag_iff.not.mpr huv⟩ : EdgeIdx_u4 n) ∈ s :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right u v0⟩
        simpa only [e, Equiv.coe_fn_symm_mk, hmem, ↓reduceDIte] using hf
      · rw [hdeg_other f g u huv, ha_eq] at *
        rw [if_pos hf]; omega
  -- Split both sides over e.symm (f, g)
  rw [← e.symm.sum_comp, ← e.symm.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hV : ValidH g
  · have hrewL : (∑ f : {a // a ∈ s} → Bool,
        if minDegEvent_u4 n k (e.symm (f, g)) then
          bernWeight_u4 p (e.symm (f, g)) * ((degBool_u4 (e.symm (f, g)) v0 : ℝ) - ((n - 1 : ℕ) : ℝ) * p)
        else 0) =
        bernWeight_u4 p g * (∑ f : {a // a ∈ s} → Bool,
          if (∀ a ∈ S_edges g, f a = true) ∧
             k ≤ (Finset.univ.filter (fun i : {a // a ∈ s} => f i = true)).card then
            bernWeight_u4 p f * (((Finset.univ.filter (fun i : {a // a ∈ s} => f i = true)).card : ℝ) -
              (Fintype.card {a // a ∈ s} : ℝ) * p)
          else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hbw' := hbw (e.symm (f, g)); rw [e.apply_symm_apply] at hbw'
      rw [hbw', hdeg_v0 f g, hcard_s]
      simp only [hmin_iff f g, hV, true_and]
      split_ifs <;> ring
    have hrewR : (∑ f : {a // a ∈ s} → Bool,
        if minDegEvent_u4 n k (e.symm (f, g)) then
          bernWeight_u4 p (e.symm (f, g)) *
            ((1 - p) * (bdryCount_u4 n k v0 (e.symm (f, g)) : ℝ) +
              ((k - bdryCount_u4 n k v0 (e.symm (f, g)) : ℕ) : ℝ) * (1 - p) *
                binomProb (n - 1 - bdryCount_u4 n k v0 (e.symm (f, g))) p (k - bdryCount_u4 n k v0 (e.symm (f, g))) /
                binomTail (n - 1 - bdryCount_u4 n k v0 (e.symm (f, g))) p (k - bdryCount_u4 n k v0 (e.symm (f, g))))
        else 0) =
        bernWeight_u4 p g * ((∑ f : {a // a ∈ s} → Bool,
          if (∀ a ∈ S_edges g, f a = true) ∧
             k ≤ (Finset.univ.filter (fun i : {a // a ∈ s} => f i = true)).card then
            bernWeight_u4 p f
          else 0) *
          ((1 - p) * ((S_edges g).card : ℝ) +
            ((k - (S_edges g).card : ℕ) : ℝ) * (1 - p) *
              binomProb (Fintype.card {a // a ∈ s} - (S_edges g).card) p (k - (S_edges g).card) /
              binomTail (Fintype.card {a // a ∈ s} - (S_edges g).card) p (k - (S_edges g).card))) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hmin : minDegEvent_u4 n k (e.symm (f, g))
      · have hcond := ((hmin_iff f g).mp hmin).2
        have hbw' := hbw (e.symm (f, g)); rw [e.apply_symm_apply] at hbw'
        rw [if_pos hmin, if_pos hcond, hbw', hbdry_eq f g hmin, hcard_s]
        ring
      · have hnot : ¬ ((∀ a ∈ S_edges g, f a = true) ∧
            k ≤ (Finset.univ.filter (fun i : {a // a ∈ s} => f i = true)).card) :=
          fun hc => hmin ((hmin_iff f g).mpr ⟨hV, hc⟩)
        rw [if_neg hmin, if_neg hnot]; ring
    rw [hrewL, hrewR, bernWeight_forced_subset_u4 hp0 hp1 (S_edges g) k]
  · have hzero : ∀ f : {a // a ∈ s} → Bool, ¬ minDegEvent_u4 n k (e.symm (f, g)) :=
      fun f hmin => hV ((hmin_iff f g).mp hmin).1
    simp [hzero]


private lemma double_counting_2D_u4 {n k : ℕ} (hk2 : 2 ≤ k) {p R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hR0 : 0 ≤ R)
    (v0 u1 u2 : Fin n) (hu1 : u1 ≠ v0) (hu2 : u2 ≠ v0) (h12 : u1 ≠ u2)
    (hR_b0 : binomProb (n - 3) p (k - 1) / binomTail (n - 3) p (k - 1) ≤ R)
    (hR_b1 : binomProb (n - 3) p (k - 2) / binomTail (n - 3) p (k - 2) ≤ R) :
    let e1 : EdgeIdx_u4 n := ⟨s(u1, v0), Sym2.mk_isDiag_iff.not.mpr hu1⟩
    let e2 : EdgeIdx_u4 n := ⟨s(u2, v0), Sym2.mk_isDiag_iff.not.mpr hu2⟩
    (∑ x : EdgeIdx_u4 n → Bool,
      if minDegEvent_u4 n k x ∧ x e1 = true ∧ x e2 = true ∧ degBool_u4 x u1 = k ∧ degBool_u4 x u2 = k then
        bernWeight_u4 p x
      else 0) ≤
    R ^ 2 * (∑ x : EdgeIdx_u4 n → Bool,
      if minDegEvent_u4 n k x ∧ x e1 = true ∧ x e2 = true then bernWeight_u4 p x else 0) := by
  classical
  intro e1 e2
  let e12 : EdgeIdx_u4 n := ⟨s(u1, u2), Sym2.mk_isDiag_iff.not.mpr h12⟩
  let E1 : Finset (EdgeIdx_u4 n) := ((incEdges_u4 n u1).erase e1).erase e12
  let E2 : Finset (EdgeIdx_u4 n) := ((incEdges_u4 n u2).erase e2).erase e12
  have he1_in : e1 ∈ incEdges_u4 n u1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left u1 v0⟩
  have he12_in1 : e12 ∈ incEdges_u4 n u1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left u1 u2⟩
  have he12_ne_e1 : e12 ≠ e1 := by
    intro h
    have h1 : s(u1, u2) = s(u1, v0) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact hu2 h2
    · exact hu1 h2
  have he2_in : e2 ∈ incEdges_u4 n u2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left u2 v0⟩
  have he12_in2 : e12 ∈ incEdges_u4 n u2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right u1 u2⟩
  have he12_ne_e2 : e12 ≠ e2 := by
    intro h
    have h1 : s(u1, u2) = s(u2, v0) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨h2, _⟩ | ⟨h2, _⟩
    · exact h12 h2
    · exact hu1 h2
  have hcard_E1 : E1.card = n - 3 := by
    dsimp [E1]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he12_ne_e1, he12_in1⟩),
      Finset.card_erase_of_mem he1_in, card_incEdges_u4]
    omega
  have hcard_E2 : E2.card = n - 3 := by
    dsimp [E2]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he12_ne_e2, he12_in2⟩),
      Finset.card_erase_of_mem he2_in, card_incEdges_u4]
    omega
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have hne12 : a ≠ e12 := (Finset.mem_erase.mp ha1).1
    have hu1_in : u1 ∈ a.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha1).2).2).2
    have hu2_in : u2 ∈ a.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha2).2).2).2
    rcases a with ⟨ae, hae⟩
    induction ae using Sym2.ind with
    | _ x y =>
      rw [Sym2.mem_iff] at hu1_in hu2_in
      apply hne12; apply Subtype.ext
      rcases hu1_in with rfl | rfl <;> rcases hu2_in with rfl | rfl
      · exact absurd rfl h12
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl h12
  let E12 : Finset (EdgeIdx_u4 n) := E1 ∪ E2
  let eOut : (EdgeIdx_u4 n → Bool) ≃ ((i : {a // a ∈ E12}) → Bool) × ((i : {a // a ∉ E12}) → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun fg a => if h : a ∈ E12 then fg.1 ⟨a, h⟩ else fg.2 ⟨a, h⟩
      left_inv := fun x => by ext a; by_cases h : a ∈ E12 <;> simp [h]
      right_inv := fun ⟨f, g⟩ => by ext ⟨a, ha⟩ <;> simp [ha] }
  let eIn : ({a // a ∈ E12} → Bool) ≃ ((i : {a // a ∈ E1}) → Bool) × ((i : {a // a ∈ E2}) → Bool) :=
    { toFun := fun f =>
        (fun i => f ⟨i.1, Finset.mem_union_left E2 i.2⟩,
         fun i => f ⟨i.1, Finset.mem_union_right E1 i.2⟩)
      invFun := fun uv a =>
        if h : a.1 ∈ E1 then uv.1 ⟨a.1, h⟩
        else uv.2 ⟨a.1, (Finset.mem_union.mp a.2).resolve_left h⟩
      left_inv := fun f => by
        ext ⟨a, ha⟩
        by_cases h1 : a ∈ E1
        · simp [h1]
        · simp [h1]
      right_inv := fun ⟨u, v⟩ => by
        ext ⟨a, ha⟩
        · simp [ha]
        · have hna : a ∉ E1 := fun h1 => Finset.disjoint_left.mp hdisj h1 ha
          simp [hna] }
  let eAll : (EdgeIdx_u4 n → Bool) ≃
      (((i : {a // a ∈ E1}) → Bool) × ((i : {a // a ∈ E2}) → Bool)) × ((i : {a // a ∉ E12}) → Bool) :=
    eOut.trans (Equiv.prodCongr eIn (Equiv.refl _))
  have hbw_all : ∀ x : EdgeIdx_u4 n → Bool,
      bernWeight_u4 p x = bernWeight_u4 p (eAll x).1.1 * bernWeight_u4 p (eAll x).1.2 * bernWeight_u4 p (eAll x).2 := by
    intro x
    have h1 : bernWeight_u4 p x = bernWeight_u4 p (eOut x).1 * bernWeight_u4 p (eOut x).2 := by
      unfold bernWeight_u4
      rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ E12)]
      congr 1; · convert rfl; rfl
    have h2 : bernWeight_u4 p (eOut x).1 = bernWeight_u4 p (eIn (eOut x).1).1 * bernWeight_u4 p (eIn (eOut x).1).2 := by
      unfold bernWeight_u4
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun a : {a // a ∈ E12} => a.1 ∈ E1)]
      congr 1
      · refine Fintype.prod_equiv
          { toFun := fun a => ⟨a.1.1, a.2⟩
            invFun := fun a => ⟨⟨a.1, Finset.mem_union_left E2 a.2⟩, a.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ (fun _ => rfl)
      · refine Fintype.prod_equiv
          { toFun := fun a => ⟨a.1.1, (Finset.mem_union.mp a.1.2).resolve_left a.2⟩
            invFun := fun a => ⟨⟨a.1, Finset.mem_union_right E1 a.2⟩,
              fun h1 => Finset.disjoint_left.mp hdisj h1 a.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ (fun _ => rfl)
    rw [h1, h2]; rfl
  have he1_notin : e1 ∉ E12 := by
    intro h; rcases Finset.mem_union.mp h with h1 | h2
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1 rfl
    · have hu2_in : u2 ∈ e1.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2).2
      rw [Sym2.mem_iff] at hu2_in
      rcases hu2_in with h | h
      · exact h12 h.symm
      · exact hu2 h
  have he2_notin : e2 ∉ E12 := by
    intro h; rcases Finset.mem_union.mp h with h1 | h2
    · have hu1_in : u1 ∈ e2.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2).2
      rw [Sym2.mem_iff] at hu1_in
      rcases hu1_in with h | h
      · exact h12 h
      · exact hu1 h
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).1 rfl
  have he12_notin : e12 ∉ E12 := by
    intro h; rcases Finset.mem_union.mp h with h1 | h2
    · exact (Finset.mem_erase.mp h1).1 rfl
    · exact (Finset.mem_erase.mp h2).1 rfl
  -- Degree decompositions for u1 and u2
  have hdeg_u1 : ∀ f1 f2 g,
      degBool_u4 (eAll.symm ((f1, f2), g)) u1 =
        (Finset.univ.filter (fun i : {a // a ∈ E1} => f1 i = true)).card +
        (if g ⟨e1, he1_notin⟩ = true then 1 else 0) +
        (if g ⟨e12, he12_notin⟩ = true then 1 else 0) := by
    intro f1 f2 g
    unfold degBool_u4
    rw [Finset.card_filter, ← Finset.add_sum_erase _ _ he1_in,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he12_ne_e1, he12_in1⟩)]
    have h1 : eAll.symm ((f1, f2), g) e1 = g ⟨e1, he1_notin⟩ := by
      simp [eAll, eOut, he1_notin]
    have h12' : eAll.symm ((f1, f2), g) e12 = g ⟨e12, he12_notin⟩ := by
      simp [eAll, eOut, he12_notin]
    have hE1_sum : (∑ a ∈ E1, if eAll.symm ((f1, f2), g) a = true then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun i : {a // a ∈ E1} => f1 i = true)).card := by
      rw [Finset.card_filter, ← Finset.sum_coe_sort E1]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha12 : a.1 ∈ E12 := Finset.mem_union_left E2 a.2
      have hval : eAll.symm ((f1, f2), g) a.1 = f1 a := by
        simp [eAll, eOut, eIn, ha12, a.2]
      rw [hval]
    rw [h1, h12', hE1_sum]; omega
  have hdeg_u2 : ∀ f1 f2 g,
      degBool_u4 (eAll.symm ((f1, f2), g)) u2 =
        (Finset.univ.filter (fun i : {a // a ∈ E2} => f2 i = true)).card +
        (if g ⟨e2, he2_notin⟩ = true then 1 else 0) +
        (if g ⟨e12, he12_notin⟩ = true then 1 else 0) := by
    intro f1 f2 g
    unfold degBool_u4
    rw [Finset.card_filter, ← Finset.add_sum_erase _ _ he2_in,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he12_ne_e2, he12_in2⟩)]
    have h2 : eAll.symm ((f1, f2), g) e2 = g ⟨e2, he2_notin⟩ := by
      simp [eAll, eOut, he2_notin]
    have h12' : eAll.symm ((f1, f2), g) e12 = g ⟨e12, he12_notin⟩ := by
      simp [eAll, eOut, he12_notin]
    have hE2_sum : (∑ a ∈ E2, if eAll.symm ((f1, f2), g) a = true then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun i : {a // a ∈ E2} => f2 i = true)).card := by
      rw [Finset.card_filter, ← Finset.sum_coe_sort E2]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha12 : a.1 ∈ E12 := Finset.mem_union_right E1 a.2
      have ha_not1 : a.1 ∉ E1 := fun h => Finset.disjoint_left.mp hdisj h a.2
      have hval : eAll.symm ((f1, f2), g) a.1 = f2 a := by
        simp [eAll, eOut, eIn, ha12, ha_not1]
      rw [hval]
    rw [h2, h12', hE2_sum]; omega
  -- Rewrite both sides over eAll.symm ((f1, f2), g) and fix g
  rw [← eAll.symm.sum_comp, ← eAll.symm.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  by_cases hg12 : g ⟨e1, he1_notin⟩ = true ∧ g ⟨e2, he2_notin⟩ = true
  · rcases hg12 with ⟨hg1, hg2⟩
    let b : ℕ := if g ⟨e12, he12_notin⟩ = true then 1 else 0
    let k1 : ℕ := k - 1 - b
    have hR_k1 : binomProb (n - 3) p k1 / binomTail (n - 3) p k1 ≤ R := by
      dsimp only [k1, b]
      split_ifs
      · rw [show k - 1 - 1 = k - 2 by omega]; exact hR_b1
      · rw [show k - 1 - 0 = k - 1 by omega]; exact hR_b0
    have hcard1 : Fintype.card {a // a ∈ E1} = n - 3 := by rw [Fintype.card_coe]; exact hcard_E1
    have hcard2 : Fintype.card {a // a ∈ E2} = n - 3 := by rw [Fintype.card_coe]; exact hcard_E2
    have hslice1 : ∀ f2 : {a // a ∈ E2} → Bool,
        (∑ f1 : {a // a ∈ E1} → Bool,
          if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
             (Finset.univ.filter (fun i => f1 i = true)).card = k1 then bernWeight_u4 p f1 else 0) ≤
        R * (∑ f1 : {a // a ∈ E1} → Bool,
          if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) then bernWeight_u4 p f1 else 0) := by
      intro f2
      have hlym := lym_slice_bound_u4 hp0 hp1 k1 (fun f1 => minDegEvent_u4 n k (eAll.symm ((f1, f2), g))) ?_ ?_
      · rw [hcard1] at hlym
        by_cases ht : 0 < binomTail (n - 3) p k1
        · have h1 : (∑ f1 : {a // a ∈ E1} → Bool,
              if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
                 (Finset.univ.filter (fun i => f1 i = true)).card = k1 then bernWeight_u4 p f1 else 0) ≤
              (∑ f1 : {a // a ∈ E1} → Bool,
                if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) then bernWeight_u4 p f1 else 0) *
              (binomProb (n - 3) p k1 / binomTail (n - 3) p k1) := by
            rw [← mul_div_assoc, le_div_iff₀ ht]; exact hlym
          have hnn : 0 ≤ ∑ f1 : {a // a ∈ E1} → Bool,
              if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) then bernWeight_u4 p f1 else 0 :=
            Finset.sum_nonneg fun f1 _ => by split_ifs <;> [exact bernWeight_nonneg_u4 hp0.le hp1.le f1; exact le_refl 0]
          have h2 := mul_le_mul_of_nonneg_left hR_k1 hnn
          linarith
        · have ht0 : binomTail (n - 3) p k1 = 0 := le_antisymm (not_lt.mp ht)
            (Finset.sum_nonneg fun j _ => by unfold binomProb; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)) (pow_nonneg (by linarith) _))
          have hkn : n - 3 < k1 := by
            by_contra hle; push Not at hle
            have hpos : 0 < binomTail (n - 3) p k1 := by
              unfold binomTail
              refine lt_of_lt_of_le (show 0 < binomProb (n - 3) p k1 by
                unfold binomProb; exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hle)) (pow_pos hp0 _)) (pow_pos (by linarith) _)) ?_
              refine Finset.single_le_sum (fun j _ => by unfold binomProb; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)) (pow_nonneg (by linarith) _)) ?_
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), le_refl _⟩
            linarith
          have hlhs0 : (∑ f1 : {a // a ∈ E1} → Bool,
              if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
                 (Finset.univ.filter (fun i => f1 i = true)).card = k1 then bernWeight_u4 p f1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun f1 _ => ?_
            have hle : (Finset.univ.filter (fun i : {a // a ∈ E1} => f1 i = true)).card ≤ n - 3 := by
              rw [← hcard1]; exact Finset.card_filter_le _ _
            rw [if_neg]; intro h; omega
          rw [hlhs0]
          exact mul_nonneg hR0 (Finset.sum_nonneg fun f1 _ => by split_ifs <;> [exact bernWeight_nonneg_u4 hp0.le hp1.le f1; exact le_refl 0])
      · intro f1a f1b hf hmin v
        refine le_trans (hmin v) ?_
        unfold degBool_u4
        refine Finset.card_le_card fun a ha => ?_
        rcases Finset.mem_filter.mp ha with ⟨ha1, ha2⟩
        refine Finset.mem_filter.mpr ⟨ha1, ?_⟩
        by_cases h12m : a ∈ E12
        · by_cases h1m : a ∈ E1
          · simp only [eAll, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
              Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, eOut, eIn,
              Equiv.coe_fn_symm_mk, h12m, h1m, ↓reduceDIte] at ha2 ⊢
            exact Bool.eq_true_of_true_le (ha2 ▸ hf ⟨a, h1m⟩)
          · simp only [eAll, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
              Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, eOut, eIn,
              Equiv.coe_fn_symm_mk, h12m, h1m, ↓reduceDIte] at ha2 ⊢
            exact ha2
        · simp only [eAll, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
            Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, eOut,
            Equiv.coe_fn_symm_mk, h12m, ↓reduceDIte] at ha2 ⊢
          exact ha2
      · intro f1 hmin
        have h1 := hmin u1
        rw [hdeg_u1 f1 f2 g, if_pos hg1] at h1
        dsimp only [k1, b]; omega
    have hslice2 : ∀ f1 : {a // a ∈ E1} → Bool,
        (∑ f2 : {a // a ∈ E2} → Bool,
          if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
             (Finset.univ.filter (fun i => f2 i = true)).card = k1 then bernWeight_u4 p f2 else 0) ≤
        R * (∑ f2 : {a // a ∈ E2} → Bool,
          if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) then bernWeight_u4 p f2 else 0) := by
      intro f1
      have hlym := lym_slice_bound_u4 hp0 hp1 k1 (fun f2 => minDegEvent_u4 n k (eAll.symm ((f1, f2), g))) ?_ ?_
      · rw [hcard2] at hlym
        by_cases ht : 0 < binomTail (n - 3) p k1
        · have h1 : (∑ f2 : {a // a ∈ E2} → Bool,
              if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
                 (Finset.univ.filter (fun i => f2 i = true)).card = k1 then bernWeight_u4 p f2 else 0) ≤
              (∑ f2 : {a // a ∈ E2} → Bool,
                if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) then bernWeight_u4 p f2 else 0) *
              (binomProb (n - 3) p k1 / binomTail (n - 3) p k1) := by
            rw [← mul_div_assoc, le_div_iff₀ ht]; exact hlym
          have hnn : 0 ≤ ∑ f2 : {a // a ∈ E2} → Bool,
              if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) then bernWeight_u4 p f2 else 0 :=
            Finset.sum_nonneg fun f2 _ => by split_ifs <;> [exact bernWeight_nonneg_u4 hp0.le hp1.le f2; exact le_refl 0]
          have h2 := mul_le_mul_of_nonneg_left hR_k1 hnn
          linarith
        · have hkn : n - 3 < k1 := by
            by_contra hle; push Not at hle
            have hpos : 0 < binomTail (n - 3) p k1 := by
              unfold binomTail
              refine lt_of_lt_of_le (show 0 < binomProb (n - 3) p k1 by
                unfold binomProb; exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hle)) (pow_pos hp0 _)) (pow_pos (by linarith) _)) ?_
              refine Finset.single_le_sum (fun j _ => by unfold binomProb; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)) (pow_nonneg (by linarith) _)) ?_
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), le_refl _⟩
            exact ht hpos
          have hlhs0 : (∑ f2 : {a // a ∈ E2} → Bool,
              if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
                 (Finset.univ.filter (fun i => f2 i = true)).card = k1 then bernWeight_u4 p f2 else 0) = 0 := by
            refine Finset.sum_eq_zero fun f2 _ => ?_
            have hle : (Finset.univ.filter (fun i : {a // a ∈ E2} => f2 i = true)).card ≤ n - 3 := by
              rw [← hcard2]; exact Finset.card_filter_le _ _
            rw [if_neg]; intro h; omega
          rw [hlhs0]
          exact mul_nonneg hR0 (Finset.sum_nonneg fun f2 _ => by split_ifs <;> [exact bernWeight_nonneg_u4 hp0.le hp1.le f2; exact le_refl 0])
      · intro f2a f2b hf hmin v
        refine le_trans (hmin v) ?_
        unfold degBool_u4
        refine Finset.card_le_card fun a ha => ?_
        rcases Finset.mem_filter.mp ha with ⟨ha1, ha2⟩
        refine Finset.mem_filter.mpr ⟨ha1, ?_⟩
        by_cases h12m : a ∈ E12
        · by_cases h1m : a ∈ E1
          · simp only [eAll, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
              Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, eOut, eIn,
              Equiv.coe_fn_symm_mk, h12m, h1m, ↓reduceDIte] at ha2 ⊢
            exact ha2
          · simp only [eAll, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
              Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, eOut, eIn,
              Equiv.coe_fn_symm_mk, h12m, h1m, ↓reduceDIte] at ha2 ⊢
            exact Bool.eq_true_of_true_le (ha2 ▸ hf ⟨a, (Finset.mem_union.mp h12m).resolve_left h1m⟩)
        · simp only [eAll, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
            Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, eOut,
            Equiv.coe_fn_symm_mk, h12m, ↓reduceDIte] at ha2 ⊢
          exact ha2
      · intro f2 hmin
        have h2 := hmin u2
        rw [hdeg_u2 f1 f2 g, if_pos hg2] at h2
        dsimp only [k1, b]; omega
    -- Combine hslice1 and hslice2
    have he1_val : ∀ f1 f2, eAll.symm ((f1, f2), g) e1 = true := fun f1 f2 => by
      simp [eAll, eOut, he1_notin, hg1]
    have he2_val : ∀ f1 f2, eAll.symm ((f1, f2), g) e2 = true := fun f1 f2 => by
      simp [eAll, eOut, he2_notin, hg2]
    have hstep1 : (∑ f2 : {a // a ∈ E2} → Bool, ∑ f1 : {a // a ∈ E1} → Bool,
        if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
           (Finset.univ.filter (fun i => f1 i = true)).card = k1 ∧
           (Finset.univ.filter (fun i => f2 i = true)).card = k1 then
          bernWeight_u4 p f1 * bernWeight_u4 p f2
        else 0) ≤
        R * (∑ f2 : {a // a ∈ E2} → Bool, ∑ f1 : {a // a ∈ E1} → Bool,
          if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
             (Finset.univ.filter (fun i => f2 i = true)).card = k1 then
            bernWeight_u4 p f1 * bernWeight_u4 p f2
          else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun f2 _ => ?_
      by_cases h2 : (Finset.univ.filter (fun i : {a // a ∈ E2} => f2 i = true)).card = k1
      · have hL : (∑ f1 : {a // a ∈ E1} → Bool,
            if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
               (Finset.univ.filter (fun i => f1 i = true)).card = k1 ∧
               (Finset.univ.filter (fun i => f2 i = true)).card = k1 then
              bernWeight_u4 p f1 * bernWeight_u4 p f2 else 0) =
            (∑ f1 : {a // a ∈ E1} → Bool,
              if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
                 (Finset.univ.filter (fun i => f1 i = true)).card = k1 then bernWeight_u4 p f1 else 0) *
            bernWeight_u4 p f2 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun f1 _ => by simp only [h2, and_true]; split_ifs <;> ring
        have hR' : (∑ f1 : {a // a ∈ E1} → Bool,
            if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
               (Finset.univ.filter (fun i => f2 i = true)).card = k1 then
              bernWeight_u4 p f1 * bernWeight_u4 p f2 else 0) =
            (∑ f1 : {a // a ∈ E1} → Bool,
              if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) then bernWeight_u4 p f1 else 0) *
            bernWeight_u4 p f2 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun f1 _ => by simp only [h2, and_true]; split_ifs <;> ring
        rw [hL, hR', ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hslice1 f2) (bernWeight_nonneg_u4 hp0.le hp1.le f2)
      · simp only [h2, and_false, ite_false, Finset.sum_const_zero, mul_zero, le_refl]
    have hstep2 : (∑ f1 : {a // a ∈ E1} → Bool, ∑ f2 : {a // a ∈ E2} → Bool,
        if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
           (Finset.univ.filter (fun i => f2 i = true)).card = k1 then
          bernWeight_u4 p f1 * bernWeight_u4 p f2
        else 0) ≤
        R * (∑ f1 : {a // a ∈ E1} → Bool, ∑ f2 : {a // a ∈ E2} → Bool,
          if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) then
            bernWeight_u4 p f1 * bernWeight_u4 p f2
          else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun f1 _ => ?_
      have hL : (∑ f2 : {a // a ∈ E2} → Bool,
          if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
             (Finset.univ.filter (fun i => f2 i = true)).card = k1 then
            bernWeight_u4 p f1 * bernWeight_u4 p f2 else 0) =
          bernWeight_u4 p f1 * (∑ f2 : {a // a ∈ E2} → Bool,
            if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
               (Finset.univ.filter (fun i => f2 i = true)).card = k1 then bernWeight_u4 p f2 else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f2 _ => by split_ifs <;> ring
      have hR' : (∑ f2 : {a // a ∈ E2} → Bool,
          if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) then
            bernWeight_u4 p f1 * bernWeight_u4 p f2 else 0) =
          bernWeight_u4 p f1 * (∑ f2 : {a // a ∈ E2} → Bool,
            if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) then bernWeight_u4 p f2 else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f2 _ => by split_ifs <;> ring
      rw [hL, hR', mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hslice2 f1) (bernWeight_nonneg_u4 hp0.le hp1.le f1)
    rw [Finset.sum_comm] at hstep1
    rw [Finset.sum_comm (f := fun f2 f1 =>
      if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
         (Finset.univ.filter (fun i => f2 i = true)).card = k1 then
        bernWeight_u4 p f1 * bernWeight_u4 p f2 else 0)] at hstep1
    have hcomb : (∑ f1 : {a // a ∈ E1} → Bool, ∑ f2 : {a // a ∈ E2} → Bool,
        if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
           (Finset.univ.filter (fun i => f1 i = true)).card = k1 ∧
           (Finset.univ.filter (fun i => f2 i = true)).card = k1 then
          bernWeight_u4 p f1 * bernWeight_u4 p f2
        else 0) ≤
        R ^ 2 * (∑ f1 : {a // a ∈ E1} → Bool, ∑ f2 : {a // a ∈ E2} → Bool,
          if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) then
            bernWeight_u4 p f1 * bernWeight_u4 p f2
          else 0) := by
      have h1 := mul_le_mul_of_nonneg_left hstep2 hR0
      linarith [show R ^ 2 = R * R by ring]
    have hrewL : (∑ uv : ({a // a ∈ E1} → Bool) × ({a // a ∈ E2} → Bool),
        if minDegEvent_u4 n k (eAll.symm (uv, g)) ∧ eAll.symm (uv, g) e1 = true ∧ eAll.symm (uv, g) e2 = true ∧
           degBool_u4 (eAll.symm (uv, g)) u1 = k ∧ degBool_u4 (eAll.symm (uv, g)) u2 = k then
          bernWeight_u4 p (eAll.symm (uv, g)) else 0) =
        bernWeight_u4 p g * (∑ f1 : {a // a ∈ E1} → Bool, ∑ f2 : {a // a ∈ E2} → Bool,
          if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) ∧
             (Finset.univ.filter (fun i => f1 i = true)).card = k1 ∧
             (Finset.univ.filter (fun i => f2 i = true)).card = k1 then
            bernWeight_u4 p f1 * bernWeight_u4 p f2 else 0) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f2 _ => ?_
      have hbw' := hbw_all (eAll.symm ((f1, f2), g)); rw [eAll.apply_symm_apply] at hbw'
      have hd1 : degBool_u4 (eAll.symm ((f1, f2), g)) u1 = k ↔
          (Finset.univ.filter (fun i : {a // a ∈ E1} => f1 i = true)).card = k1 := by
        rw [hdeg_u1, if_pos hg1]; dsimp only [k1, b]; split_ifs <;> omega
      have hd2 : degBool_u4 (eAll.symm ((f1, f2), g)) u2 = k ↔
          (Finset.univ.filter (fun i : {a // a ∈ E2} => f2 i = true)).card = k1 := by
        rw [hdeg_u2, if_pos hg2]; dsimp only [k1, b]; split_ifs <;> omega
      rw [hbw']
      simp only [he1_val, he2_val, true_and, hd1, hd2]
      split_ifs <;> ring
    have hrewR : (∑ uv : ({a // a ∈ E1} → Bool) × ({a // a ∈ E2} → Bool),
        if minDegEvent_u4 n k (eAll.symm (uv, g)) ∧ eAll.symm (uv, g) e1 = true ∧ eAll.symm (uv, g) e2 = true then
          bernWeight_u4 p (eAll.symm (uv, g)) else 0) =
        bernWeight_u4 p g * (∑ f1 : {a // a ∈ E1} → Bool, ∑ f2 : {a // a ∈ E2} → Bool,
          if minDegEvent_u4 n k (eAll.symm ((f1, f2), g)) then
            bernWeight_u4 p f1 * bernWeight_u4 p f2 else 0) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f2 _ => ?_
      have hbw' := hbw_all (eAll.symm ((f1, f2), g)); rw [eAll.apply_symm_apply] at hbw'
      rw [hbw']
      simp only [he1_val, he2_val, and_true]
      split_ifs <;> ring
    rw [hrewL, hrewR, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hcomb (bernWeight_nonneg_u4 hp0.le hp1.le g)
  · have hzeroL : ∀ uv : ({a // a ∈ E1} → Bool) × ({a // a ∈ E2} → Bool),
        ¬ (minDegEvent_u4 n k (eAll.symm (uv, g)) ∧ eAll.symm (uv, g) e1 = true ∧ eAll.symm (uv, g) e2 = true ∧
           degBool_u4 (eAll.symm (uv, g)) u1 = k ∧ degBool_u4 (eAll.symm (uv, g)) u2 = k) := by
      rintro ⟨f1, f2⟩ ⟨_, h1, h2, _, _⟩
      simp only [eAll, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, eOut, Equiv.coe_fn_symm_mk,
        he1_notin, he2_notin, ↓reduceDIte] at h1 h2
      exact hg12 ⟨h1, h2⟩
    have hzeroR : ∀ uv : ({a // a ∈ E1} → Bool) × ({a // a ∈ E2} → Bool),
        ¬ (minDegEvent_u4 n k (eAll.symm (uv, g)) ∧ eAll.symm (uv, g) e1 = true ∧ eAll.symm (uv, g) e2 = true) := by
      rintro ⟨f1, f2⟩ ⟨_, h1, h2⟩
      simp only [eAll, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, eOut, Equiv.coe_fn_symm_mk,
        he1_notin, he2_notin, ↓reduceDIte] at h1 h2
      exact hg12 ⟨h1, h2⟩
    simp [hzeroL, hzeroR]

private lemma second_moment_bdryCount_u4 {n k : ℕ} (hk2 : 2 ≤ k) {p R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hR0 : 0 ≤ R) (v0 : Fin n)
    (hR_b0 : binomProb (n - 3) p (k - 1) / binomTail (n - 3) p (k - 1) ≤ R)
    (hR_b1 : binomProb (n - 3) p (k - 2) / binomTail (n - 3) p (k - 2) ≤ R) :
    (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x * (bdryCount_u4 n k v0 x : ℝ) ^ 2 else 0) ≤
    (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x * (bdryCount_u4 n k v0 x : ℝ) else 0) +
    R ^ 2 * (∑ x : EdgeIdx_u4 n → Bool,
      if minDegEvent_u4 n k x then bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) * ((degBool_u4 x v0 : ℝ) - 1)) else 0) := by
  classical
  let P_pair : Fin n → Fin n → (EdgeIdx_u4 n → Bool) → Prop := fun u1 u2 x =>
    ∃ (h1 : u1 ≠ v0) (h2 : u2 ≠ v0), u1 ≠ u2 ∧
      x ⟨s(u1, v0), Sym2.mk_isDiag_iff.not.mpr h1⟩ = true ∧
      x ⟨s(u2, v0), Sym2.mk_isDiag_iff.not.mpr h2⟩ = true
  have hsq_bdry : ∀ x : EdgeIdx_u4 n → Bool,
      (bdryCount_u4 n k v0 x : ℝ) ^ 2 = (bdryCount_u4 n k v0 x : ℝ) +
        ∑ u1 : Fin n, ∑ u2 : Fin n,
          if P_pair u1 u2 x ∧ degBool_u4 x u1 = k ∧ degBool_u4 x u2 = k then (1 : ℝ) else 0 := by
    intro x
    let S := Finset.univ.filter (fun u : Fin n =>
      ∃ h : u ≠ v0, x ⟨s(u, v0), Sym2.mk_isDiag_iff.not.mpr h⟩ = true ∧ degBool_u4 x u = k)
    have hcard_sq : (S.card : ℝ) ^ 2 = (S.card : ℝ) +
        ∑ u1 : Fin n, ∑ u2 : Fin n, if u1 ∈ S ∧ u2 ∈ S ∧ u1 ≠ u2 then (1 : ℝ) else 0 := by
      have h1 : (S.card : ℝ) ^ 2 = ∑ u1 ∈ S, ∑ u2 ∈ S, (1 : ℝ) := by
        simp [sq]
      have h2 : ∑ u1 ∈ S, ∑ u2 ∈ S, (1 : ℝ) =
          (S.card : ℝ) + ∑ u1 ∈ S, ∑ u2 ∈ S, if u1 ≠ u2 then (1 : ℝ) else 0 := by
        have hdiag : ∀ u1 ∈ S, ∑ u2 ∈ S, (1 : ℝ) = (1 : ℝ) + ∑ u2 ∈ S, if u1 ≠ u2 then (1 : ℝ) else 0 := by
          intro u1 hu1
          rw [← Finset.add_sum_erase _ _ hu1]
          congr 1
          rw [← Finset.sum_filter]
          have : S.filter (fun u2 => u1 ≠ u2) = S.erase u1 := by ext u2; simp [ne_comm, and_comm]
          rw [this]
        rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h3 : ∑ u1 ∈ S, ∑ u2 ∈ S, (if u1 ≠ u2 then (1 : ℝ) else 0) =
          ∑ u1 : Fin n, ∑ u2 : Fin n, if u1 ∈ S ∧ u2 ∈ S ∧ u1 ≠ u2 then (1 : ℝ) else 0 := by
        symm
        have hS : Finset.univ.filter (· ∈ S) = S := by ext u; simp
        calc ∑ u1 : Fin n, ∑ u2 : Fin n, (if u1 ∈ S ∧ u2 ∈ S ∧ u1 ≠ u2 then (1 : ℝ) else 0)
            = ∑ u1 : Fin n, if u1 ∈ S then ∑ u2 : Fin n, (if u2 ∈ S ∧ u1 ≠ u2 then (1 : ℝ) else 0) else 0 := by
              refine Finset.sum_congr rfl fun u1 _ => ?_
              by_cases hu1 : u1 ∈ S <;> simp [hu1]
          _ = ∑ u1 ∈ S, ∑ u2 : Fin n, if u2 ∈ S ∧ u1 ≠ u2 then (1 : ℝ) else 0 := by
              rw [← Finset.sum_filter, hS]
          _ = ∑ u1 ∈ S, ∑ u2 ∈ S, if u1 ≠ u2 then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun u1 _ => ?_
              calc ∑ u2 : Fin n, (if u2 ∈ S ∧ u1 ≠ u2 then (1 : ℝ) else 0)
                  = ∑ u2 : Fin n, if u2 ∈ S then (if u1 ≠ u2 then (1 : ℝ) else 0) else 0 :=
                    Finset.sum_congr rfl fun u2 _ => by by_cases hu2 : u2 ∈ S <;> simp [hu2]
                _ = ∑ u2 ∈ S, if u1 ≠ u2 then (1 : ℝ) else 0 := by rw [← Finset.sum_filter, hS]
      rw [h1, h2, h3]
    change (S.card : ℝ) ^ 2 = (S.card : ℝ) + _
    rw [hcard_sq]
    congr 1
    refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
    have hiff : (u1 ∈ S ∧ u2 ∈ S ∧ u1 ≠ u2) ↔ (P_pair u1 u2 x ∧ degBool_u4 x u1 = k ∧ degBool_u4 x u2 = k) := by
      simp only [S, P_pair, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, hx1, hd1⟩, ⟨h2, hx2, hd2⟩, h12⟩; exact ⟨⟨h1, h2, h12, hx1, hx2⟩, hd1, hd2⟩
      · rintro ⟨⟨h1, h2, h12, hx1, hx2⟩, hd1, hd2⟩; exact ⟨⟨h1, hx1, hd1⟩, ⟨h2, hx2, hd2⟩, h12⟩
    by_cases h : u1 ∈ S ∧ u2 ∈ S ∧ u1 ≠ u2
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  have hsq_deg : ∀ x : EdgeIdx_u4 n → Bool,
      (degBool_u4 x v0 : ℝ) * ((degBool_u4 x v0 : ℝ) - 1) =
        ∑ u1 : Fin n, ∑ u2 : Fin n, if P_pair u1 u2 x then (1 : ℝ) else 0 := by
    intro x
    let Nv := Finset.univ.filter (fun u : Fin n =>
      ∃ h : u ≠ v0, x ⟨s(u, v0), Sym2.mk_isDiag_iff.not.mpr h⟩ = true)
    have hcard_Nv : Nv.card = degBool_u4 x v0 := by
      unfold degBool_u4
      refine Finset.card_bij
        (fun u hu => ⟨s(u, v0), Sym2.mk_isDiag_iff.not.mpr (Finset.mem_filter.mp hu).2.1⟩) ?_ ?_ ?_
      · intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨h, hx⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right u v0⟩, hx⟩
      · intro u1 hu1 u2 hu2 heq
        have h1 : s(u1, v0) = s(u2, v0) := congrArg Subtype.val heq
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h (Finset.mem_filter.mp hu1).2.1
      · rintro ⟨e, he⟩ hmem
        have hv : v0 ∈ e := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
        have hx : x ⟨e, he⟩ = true := (Finset.mem_filter.mp hmem).2
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he
          rw [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm, ?_⟩, Subtype.ext Sym2.eq_swap⟩
            have heq : (⟨s(b, v0), Sym2.mk_isDiag_iff.not.mpr hab.symm⟩ : EdgeIdx_u4 n) = ⟨s(v0, b), he⟩ :=
              Subtype.ext Sym2.eq_swap
            rwa [heq]
          · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hx⟩, Subtype.ext rfl⟩
    rw [← hcard_Nv]
    have h1 : (Nv.card : ℝ) * ((Nv.card : ℝ) - 1) =
        ∑ u1 ∈ Nv, ∑ u2 ∈ Nv, if u1 ≠ u2 then (1 : ℝ) else 0 := by
      have hdiag : ∀ u1 ∈ Nv, ∑ u2 ∈ Nv, (if u1 ≠ u2 then (1 : ℝ) else 0) = (Nv.card : ℝ) - 1 := by
        intro u1 hu1
        rw [← Finset.sum_filter]
        have : Nv.filter (fun u2 => u1 ≠ u2) = Nv.erase u1 := by ext u2; simp [ne_comm, and_comm]
        rw [this, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hu1]
        have hpos : 1 ≤ Nv.card := Finset.card_pos.mpr ⟨u1, hu1⟩
        rw [Nat.cast_sub hpos]; simp
      rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    have h2 : ∑ u1 ∈ Nv, ∑ u2 ∈ Nv, (if u1 ≠ u2 then (1 : ℝ) else 0) =
        ∑ u1 : Fin n, ∑ u2 : Fin n, if u1 ∈ Nv ∧ u2 ∈ Nv ∧ u1 ≠ u2 then (1 : ℝ) else 0 := by
      symm
      have hN : Finset.univ.filter (· ∈ Nv) = Nv := by ext u; simp
      calc ∑ u1 : Fin n, ∑ u2 : Fin n, (if u1 ∈ Nv ∧ u2 ∈ Nv ∧ u1 ≠ u2 then (1 : ℝ) else 0)
          = ∑ u1 : Fin n, if u1 ∈ Nv then ∑ u2 : Fin n, (if u2 ∈ Nv ∧ u1 ≠ u2 then (1 : ℝ) else 0) else 0 := by
            refine Finset.sum_congr rfl fun u1 _ => ?_
            by_cases hu1 : u1 ∈ Nv <;> simp [hu1]
        _ = ∑ u1 ∈ Nv, ∑ u2 : Fin n, if u2 ∈ Nv ∧ u1 ≠ u2 then (1 : ℝ) else 0 := by
            rw [← Finset.sum_filter, hN]
        _ = ∑ u1 ∈ Nv, ∑ u2 ∈ Nv, if u1 ≠ u2 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun u1 _ => ?_
            calc ∑ u2 : Fin n, (if u2 ∈ Nv ∧ u1 ≠ u2 then (1 : ℝ) else 0)
                = ∑ u2 : Fin n, if u2 ∈ Nv then (if u1 ≠ u2 then (1 : ℝ) else 0) else 0 :=
                  Finset.sum_congr rfl fun u2 _ => by by_cases hu2 : u2 ∈ Nv <;> simp [hu2]
              _ = ∑ u2 ∈ Nv, if u1 ≠ u2 then (1 : ℝ) else 0 := by rw [← Finset.sum_filter, hN]
    rw [h2]
    refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
    have hiff : (u1 ∈ Nv ∧ u2 ∈ Nv ∧ u1 ≠ u2) ↔ P_pair u1 u2 x := by
      simp only [Nv, P_pair, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, hx1⟩, ⟨h2, hx2⟩, h12⟩; exact ⟨h1, h2, h12, hx1, hx2⟩
      · rintro ⟨h1, h2, h12, hx1, hx2⟩; exact ⟨⟨h1, hx1⟩, ⟨h2, hx2⟩, h12⟩
    by_cases h : u1 ∈ Nv ∧ u2 ∈ Nv ∧ u1 ≠ u2
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  -- Expand LHS and RHS
  have hLHS : (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x * (bdryCount_u4 n k v0 x : ℝ) ^ 2 else 0) =
      (∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x * (bdryCount_u4 n k v0 x : ℝ) else 0) +
      ∑ u1 : Fin n, ∑ u2 : Fin n, ∑ x : EdgeIdx_u4 n → Bool,
        if minDegEvent_u4 n k x ∧ P_pair u1 u2 x ∧ degBool_u4 x u1 = k ∧ degBool_u4 x u2 = k then bernWeight_u4 p x else 0 := by
    have h1 : ∀ x : EdgeIdx_u4 n → Bool,
        (if minDegEvent_u4 n k x then bernWeight_u4 p x * (bdryCount_u4 n k v0 x : ℝ) ^ 2 else 0) =
        (if minDegEvent_u4 n k x then bernWeight_u4 p x * (bdryCount_u4 n k v0 x : ℝ) else 0) +
        ∑ u1 : Fin n, ∑ u2 : Fin n,
          if minDegEvent_u4 n k x ∧ P_pair u1 u2 x ∧ degBool_u4 x u1 = k ∧ degBool_u4 x u2 = k then bernWeight_u4 p x else 0 := by
      intro x
      by_cases hx : minDegEvent_u4 n k x
      · rw [if_pos hx, if_pos hx, hsq_bdry x, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun u1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u2 _ => by simp [hx]
      · simp [hx]
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u1 _ => Finset.sum_comm
  have hRHS : (∑ x : EdgeIdx_u4 n → Bool,
      if minDegEvent_u4 n k x then bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) * ((degBool_u4 x v0 : ℝ) - 1)) else 0) =
      ∑ u1 : Fin n, ∑ u2 : Fin n, ∑ x : EdgeIdx_u4 n → Bool,
        if minDegEvent_u4 n k x ∧ P_pair u1 u2 x then bernWeight_u4 p x else 0 := by
    have h1 : ∀ x : EdgeIdx_u4 n → Bool,
        (if minDegEvent_u4 n k x then bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) * ((degBool_u4 x v0 : ℝ) - 1)) else 0) =
        ∑ u1 : Fin n, ∑ u2 : Fin n, if minDegEvent_u4 n k x ∧ P_pair u1 u2 x then bernWeight_u4 p x else 0 := by
      intro x
      by_cases hx : minDegEvent_u4 n k x
      · rw [if_pos hx, hsq_deg x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u2 _ => by simp [hx]
      · simp [hx]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u1 _ => Finset.sum_comm
  rw [hLHS, hRHS, Finset.mul_sum]
  refine add_le_add (le_refl _) (Finset.sum_le_sum fun u1 _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u2 _ => ?_
  by_cases hdist : u1 ≠ v0 ∧ u2 ≠ v0 ∧ u1 ≠ u2
  · rcases hdist with ⟨hu1, hu2, h12⟩
    have h2d := double_counting_2D_u4 hk2 hp0 hp1 hR0 v0 u1 u2 hu1 hu2 h12 hR_b0 hR_b1
    dsimp only at h2d
    have hL_eq : (∑ x : EdgeIdx_u4 n → Bool,
        if minDegEvent_u4 n k x ∧ P_pair u1 u2 x ∧ degBool_u4 x u1 = k ∧ degBool_u4 x u2 = k then bernWeight_u4 p x else 0) =
        ∑ x : EdgeIdx_u4 n → Bool,
        if minDegEvent_u4 n k x ∧ x ⟨s(u1, v0), Sym2.mk_isDiag_iff.not.mpr hu1⟩ = true ∧
           x ⟨s(u2, v0), Sym2.mk_isDiag_iff.not.mpr hu2⟩ = true ∧ degBool_u4 x u1 = k ∧ degBool_u4 x u2 = k then
          bernWeight_u4 p x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hiff : (minDegEvent_u4 n k x ∧ P_pair u1 u2 x ∧ degBool_u4 x u1 = k ∧ degBool_u4 x u2 = k) ↔
          (minDegEvent_u4 n k x ∧ x ⟨s(u1, v0), Sym2.mk_isDiag_iff.not.mpr hu1⟩ = true ∧
           x ⟨s(u2, v0), Sym2.mk_isDiag_iff.not.mpr hu2⟩ = true ∧ degBool_u4 x u1 = k ∧ degBool_u4 x u2 = k) := by
        simp only [P_pair]
        constructor
        · rintro ⟨hm, ⟨_, _, _, hx1, hx2⟩, hd1, hd2⟩; exact ⟨hm, hx1, hx2, hd1, hd2⟩
        · rintro ⟨hm, hx1, hx2, hd1, hd2⟩; exact ⟨hm, ⟨hu1, hu2, h12, hx1, hx2⟩, hd1, hd2⟩
      by_cases h : minDegEvent_u4 n k x ∧ P_pair u1 u2 x ∧ degBool_u4 x u1 = k ∧ degBool_u4 x u2 = k
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    have hR_eq : (∑ x : EdgeIdx_u4 n → Bool,
        if minDegEvent_u4 n k x ∧ P_pair u1 u2 x then bernWeight_u4 p x else 0) =
        ∑ x : EdgeIdx_u4 n → Bool,
        if minDegEvent_u4 n k x ∧ x ⟨s(u1, v0), Sym2.mk_isDiag_iff.not.mpr hu1⟩ = true ∧
           x ⟨s(u2, v0), Sym2.mk_isDiag_iff.not.mpr hu2⟩ = true then bernWeight_u4 p x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hiff : (minDegEvent_u4 n k x ∧ P_pair u1 u2 x) ↔
          (minDegEvent_u4 n k x ∧ x ⟨s(u1, v0), Sym2.mk_isDiag_iff.not.mpr hu1⟩ = true ∧
           x ⟨s(u2, v0), Sym2.mk_isDiag_iff.not.mpr hu2⟩ = true) := by
        simp only [P_pair]
        constructor
        · rintro ⟨hm, ⟨_, _, _, hx1, hx2⟩⟩; exact ⟨hm, hx1, hx2⟩
        · rintro ⟨hm, hx1, hx2⟩; exact ⟨hm, ⟨hu1, hu2, h12, hx1, hx2⟩⟩
      by_cases h : minDegEvent_u4 n k x ∧ P_pair u1 u2 x
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    rw [hL_eq, hR_eq]
    exact h2d
  · have hno : ∀ x : EdgeIdx_u4 n → Bool, ¬ P_pair u1 u2 x := by
      rintro x ⟨h1, h2, h12, _, _⟩; exact hdist ⟨h1, h2, h12⟩
    simp [hno]

/- ==================== BEGIN SECTION 5 ==================== -/

private lemma millsR_mul_add_le_one_u4 {z : ℝ} (hz : -1 / 50 ≤ z) :
    millsR z * (z + millsR z) ≤ 1 := by
  have hr_pos : 0 < millsR z := millsR_pos_u4 (by linarith)
  by_cases hz0 : z ≤ 0
  · have hphi : (123 / 100 : ℝ) ≤ Phi z := by
      linarith [Phi_ge_on_neg_u4 hz0, sqrt_pi_div_two_gt_u4]
    have hr_le : millsR z ≤ 100 / 123 := by
      unfold millsR
      rw [div_le_iff₀ (by linarith)]
      linarith [gpdf_le_one_u4 z]
    have h1 : z + millsR z ≤ millsR z := by linarith
    nlinarith
  · push Not at hz0
    have hint_ge : z * gpdf z ≤ ∫ t in (0 : ℝ)..z, gpdf t := by
      have hconst : ∫ _ in (0 : ℝ)..z, gpdf z = z * gpdf z := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (le_of_lt hz0)
        intervalIntegrable_const (gpdf_continuous_u4.intervalIntegrable _ _) fun t ht => ?_
      unfold gpdf
      apply Real.exp_le_exp.mpr
      have ht0 : 0 ≤ t := ht.1
      have htz : t ≤ z := ht.2
      nlinarith
    have hphi_ge : (z + 1) * gpdf z ≤ Phi z := by
      unfold Phi
      have hg1 : gpdf z ≤ 1 := gpdf_le_one_u4 z
      have hsq : (1 : ℝ) ≤ Real.sqrt (Real.pi / 2) := by linarith [sqrt_pi_div_two_gt_u4]
      linarith
    have hphi_pos : 0 < Phi z := Phi_pos_u4 (by linarith)
    have hr_le : millsR z ≤ 1 / (z + 1) := by
      unfold millsR
      rw [div_le_div_iff₀ hphi_pos (by linarith)]
      linarith
    have hsum_le : z + millsR z ≤ z + 1 := by
      have : 1 / (z + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    calc millsR z * (z + millsR z)
        ≤ (1 / (z + 1)) * (z + 1) := by
          exact mul_le_mul hr_le hsum_le (by linarith) (by positivity)
      _ = 1 := by field_simp

private lemma millsR_lipschitz_le_u4 {a b : ℝ} (ha : -1 / 50 ≤ a) (hab : a ≤ b) :
    millsR a ≤ millsR b + (b - a) := by
  let f : ℝ → ℝ := fun t => millsR t + t
  have hmono : MonotoneOn f (Set.Ici (-1 / 50 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => ((hasDerivAt_millsR_u4 (by linarith [Set.mem_Ici.mp hx])).add
        (hasDerivAt_id x)).continuousAt.continuousWithinAt)
      (fun x hx => ((hasDerivAt_millsR_u4 (by linarith [Set.mem_Ici.mp (interior_subset hx)])).add
        (hasDerivAt_id x)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' : -1 / 50 ≤ x := Set.mem_Ici.mp (interior_subset hx)
    have hd : HasDerivAt f (-millsR x * (x + millsR x) + 1) x :=
      (hasDerivAt_millsR_u4 (by linarith : -1 ≤ x)).add (hasDerivAt_id x)
    rw [hd.deriv]
    linarith [millsR_mul_add_le_one_u4 hx']
  have hle := hmono (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (le_trans ha hab)) hab
  dsimp [f] at hle
  linarith


private lemma z_add_millsR_nonneg_u4 {z : ℝ} (hz : -1 / 50 ≤ z) : 0 ≤ z + millsR z := by
  by_cases hzp : 0 ≤ z
  · linarith [millsR_pos_u4 (by linarith : -1 ≤ z)]
  · push Not at hzp
    have h1 := millsR_antitoneOn_u4 (Set.mem_Ici.mpr hz)
      (Set.mem_Ici.mpr (by norm_num : (-1 / 50 : ℝ) ≤ 0)) (le_of_lt hzp)
    have h2 : (1 / 2 : ℝ) ≤ millsR 0 := by
      unfold millsR gpdf Phi
      simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero,
        intervalIntegral.integral_same, add_zero]
      rw [le_div_iff₀ (by linarith [sqrt_pi_div_two_gt_u4])]
      have : Real.sqrt (Real.pi / 2) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_d4]
      linarith
    linarith

private lemma P_event_ge_pow_binomTail_u4 {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binomTail (n - 1) p k) ^ n ≤ P_event_u4 n k p := by
  classical
  have hinc : ∀ v : Fin n, ∀ x y : EdgeIdx_u4 n → Bool, (∀ a, x a ≤ y a) →
      k ≤ degBool_u4 x v → k ≤ degBool_u4 y v := by
    intro v x y hxy hkx
    refine le_trans hkx ?_
    unfold degBool_u4
    refine Finset.card_le_card fun e he => ?_
    rw [Finset.mem_filter] at he ⊢
    refine ⟨he.1, ?_⟩
    have hle := hxy e
    rw [he.2] at hle
    cases hy : y e
    · exact absurd (by simpa [hy] using hle) (by decide)
    · rfl
  have hh := harris_finset_prod_u4 hp0 hp1 (fun v x => k ≤ degBool_u4 x v) hinc (Finset.univ : Finset (Fin n))
  have hlhs : ∏ v ∈ (Finset.univ : Finset (Fin n)),
      (∑ x : EdgeIdx_u4 n → Bool, if k ≤ degBool_u4 x v then bernWeight_u4 p x else 0) =
      (binomTail (n - 1) p k) ^ n := by
    have hterm : ∀ v : Fin n,
        (∑ x : EdgeIdx_u4 n → Bool, if k ≤ degBool_u4 x v then bernWeight_u4 p x else 0) =
        binomTail (n - 1) p k := by
      intro v
      unfold degBool_u4
      rw [bernWeight_tail_prob_u4 p (incEdges_u4 n v) k, card_incEdges_u4]
    simp_rw [hterm]
    simp
  rw [hlhs] at hh
  refine le_trans hh (le_of_eq ?_)
  unfold P_event_u4 minDegEvent_u4
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

private lemma P_event_pos_u4 {n k : ℕ} {p : ℝ} (hk : k ≤ n - 1) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < P_event_u4 n k p := by
  classical
  unfold P_event_u4
  have h1 : ∀ x : EdgeIdx_u4 n → Bool, 0 ≤ (if minDegEvent_u4 n k x then bernWeight_u4 p x else 0) := by
    intro x; split_ifs
    · exact bernWeight_nonneg_u4 (le_of_lt hp0) (le_of_lt hp1) x
    · exact le_rfl
  have htrue : minDegEvent_u4 n k (fun _ => true) := by
    intro v
    unfold degBool_u4
    have hfilt : (incEdges_u4 n v).filter (fun _ => true = true) = incEdges_u4 n v := by
      ext e; simp
    rw [hfilt, card_incEdges_u4]
    exact hk
  have hle : bernWeight_u4 p (fun _ : EdgeIdx_u4 n => true) ≤
      ∑ x : EdgeIdx_u4 n → Bool, if minDegEvent_u4 n k x then bernWeight_u4 p x else 0 := by
    have := Finset.single_le_sum (f := fun x : EdgeIdx_u4 n → Bool => if minDegEvent_u4 n k x then bernWeight_u4 p x else 0)
      (fun x _ => h1 x) (Finset.mem_univ (fun _ : EdgeIdx_u4 n => true))
    simpa [htrue] using this
  exact lt_of_lt_of_le (bernWeight_pos_u4 (α := EdgeIdx_u4 n) hp0 hp1 (fun _ => true)) hle

private lemma exp_neg_57_div_10_le_u4 : Real.exp (-(57 / 10 : ℝ)) ≤ 34 / 10000 := by
  have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he5 : (2718 / 1000 : ℝ) ^ 5 ≤ Real.exp 5 := by
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    exact pow_le_pow_left₀ (by norm_num) he1 5
  have he07 : (2 : ℝ) ≤ Real.exp (7 / 10) := by
    have := exp_ge_cubic_u4 (u := (7 / 10 : ℝ)) (by norm_num)
    linarith
  have he57 : (296 : ℝ) ≤ Real.exp (57 / 10) := by
    have hsplit : Real.exp (57 / 10) = Real.exp 5 * Real.exp (7 / 10) := by
      rw [← Real.exp_add]; norm_num
    rw [hsplit]
    have h1 : (148 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 5 := by norm_num
    nlinarith
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

private lemma P_event_p1_ge_u4 {m : ℕ} (hm : 10 ^ 24 ≤ m) :
    let k := Nat.ceil ((m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m)
    let p1 := (1 / 2 : ℝ) + (24 / 20 : ℝ) / Real.sqrt m
    (993 / 1000 : ℝ) ^ m ≤ P_event_u4 (2 * m) k p1 := by
  intro k p1
  have hmR : (10 ^ 24 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsm : (10 ^ 12 : ℝ) ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hsm_pos : 0 < Real.sqrt m := by linarith
  have hsm_sq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
  have hp1_lo : 0 ≤ p1 := by dsimp [p1]; positivity
  have hp1_hi : p1 ≤ 1 := by
    dsimp [p1]
    have : (24 / 20 : ℝ) / Real.sqrt m ≤ 1 / 2 := by rw [div_le_iff₀ hsm_pos]; linarith
    linarith
  have hk_le : (k : ℝ) ≤ (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m by positivity)
    linarith
  have hn_cast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
  have hgap : (2388 / 1000 : ℝ) * Real.sqrt m ≤ ((2 * m - 1 : ℕ) : ℝ) * p1 - (k : ℝ) := by
    rw [hn_cast]
    have hmul : (2 * (m : ℝ) - 1) * p1 =
        (m : ℝ) + (12 / 5 : ℝ) * Real.sqrt m - 1 / 2 - (6 / 5 : ℝ) / Real.sqrt m := by
      dsimp [p1]
      have : (m : ℝ) / Real.sqrt m = Real.sqrt m := by
        rw [div_eq_iff (ne_of_gt hsm_pos), ← sq, hsm_sq]
      ring_nf
      rw [show (m : ℝ) * (Real.sqrt m)⁻¹ = Real.sqrt m by rw [← div_eq_mul_inv, this]]
    have hsmall : (6 / 5 : ℝ) / Real.sqrt m ≤ 1 / 2 := by rw [div_le_iff₀ hsm_pos]; linarith
    linarith
  set lam : ℝ := (4776 / 1000 : ℝ) / Real.sqrt m
  have hlam0 : 0 ≤ lam := by dsimp [lam]; positivity
  have hlam1 : lam ≤ 1 / 2 := by dsimp [lam]; rw [div_le_iff₀ hsm_pos]; linarith
  have hexp_le : -lam * (((2 * m - 1 : ℕ) : ℝ) * p1 - (k : ℝ)) +
      ((2 * m - 1 : ℕ) : ℝ) * (lam ^ 2 / 8 + lam ^ 3 / 12) ≤ -(57 / 10 : ℝ) := by
    have hterm1 : -lam * (((2 * m - 1 : ℕ) : ℝ) * p1 - (k : ℝ)) ≤ -(11405 / 1000 : ℝ) := by
      have hprod : lam * ((2388 / 1000 : ℝ) * Real.sqrt m) = (4776 / 1000) * (2388 / 1000) := by
        dsimp [lam]; field_simp
      have h1 : lam * ((2388 / 1000 : ℝ) * Real.sqrt m) ≤
          lam * (((2 * m - 1 : ℕ) : ℝ) * p1 - (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hgap hlam0
      linarith
    have hterm2 : ((2 * m - 1 : ℕ) : ℝ) * (lam ^ 2 / 8 + lam ^ 3 / 12) ≤ 5704 / 1000 := by
      have hn_le : ((2 * m - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by rw [hn_cast]; linarith
      have h2m_lam2 : 2 * (m : ℝ) * (lam ^ 2 / 8) = (4776 / 1000 : ℝ) ^ 2 / 4 := by
        dsimp [lam]
        rw [div_pow, hsm_sq]
        field_simp
        norm_num
      have h2m_lam3 : 2 * (m : ℝ) * (lam ^ 3 / 12) ≤ 1 / 1000 := by
        dsimp [lam]
        have hrew : 2 * (m : ℝ) * (((4776 / 1000 : ℝ) / Real.sqrt m) ^ 3 / 12) =
            (4776 / 1000 : ℝ) ^ 3 / (6 * Real.sqrt m) := by
          rw [div_pow, show Real.sqrt m ^ 3 = Real.sqrt m ^ 2 * Real.sqrt m by ring, hsm_sq]
          field_simp
          ring
        rw [hrew, div_le_iff₀ (by positivity)]
        linarith
      have hpos : 0 ≤ lam ^ 2 / 8 + lam ^ 3 / 12 := by positivity
      have hstep : ((2 * m - 1 : ℕ) : ℝ) * (lam ^ 2 / 8 + lam ^ 3 / 12) ≤
          2 * (m : ℝ) * (lam ^ 2 / 8) + 2 * (m : ℝ) * (lam ^ 3 / 12) := by
        nlinarith
      linarith
    linarith
  have htail : (9966 / 10000 : ℝ) ≤ binomTail (2 * m - 1) p1 k := by
    have h1 := binomTail_ge_one_sub_u4 (n := 2 * m - 1) (k := k) hp1_lo hp1_hi hlam0 hlam1
    have h2 : Real.exp (-lam * (((2 * m - 1 : ℕ) : ℝ) * p1 - (k : ℝ)) +
        ((2 * m - 1 : ℕ) : ℝ) * (lam ^ 2 / 8 + lam ^ 3 / 12)) ≤ 34 / 10000 :=
      le_trans (Real.exp_le_exp.mpr hexp_le) exp_neg_57_div_10_le_u4
    linarith
  have hpow : (993 / 1000 : ℝ) ^ m ≤ (binomTail (2 * m - 1) p1 k) ^ (2 * m) := by
    rw [show 2 * m = 2 * m from rfl, pow_mul]
    refine pow_le_pow_left₀ (by norm_num) ?_ m
    have hsq : (993 / 1000 : ℝ) ≤ (9966 / 10000 : ℝ) ^ 2 := by norm_num
    nlinarith
  exact le_trans hpow (P_event_ge_pow_binomTail_u4 hp1_lo hp1_hi)

private noncomputable def z_of_p (m : ℕ) (p : ℝ) : ℝ :=
  2 * Real.sqrt (2 * (m : ℝ)) * (p - 1 / 2) - Real.sqrt 2 / 100

private lemma z_of_p_half_u4 (m : ℕ) : z_of_p m (1 / 2) = z0 := by
  unfold z_of_p z0; ring

private lemma z_of_p_p1_u4 {m : ℕ} (hm : 1 ≤ m) :
    z_of_p m ((1 / 2 : ℝ) + (24 / 20 : ℝ) / Real.sqrt m) = z1 := by
  unfold z_of_p z1
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  rw [show Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt m by
    rw [Real.sqrt_mul (by norm_num)]]
  field_simp
  ring

private lemma hasDerivAt_z_of_p_u4 (m : ℕ) (p : ℝ) :
    HasDerivAt (z_of_p m) (2 * Real.sqrt (2 * (m : ℝ))) p := by
  unfold z_of_p
  have h1 : HasDerivAt (fun q : ℝ => q - 1 / 2) 1 p := by
    simpa using (hasDerivAt_id p).sub_const (1 / 2 : ℝ)
  simpa using (h1.const_mul (2 * Real.sqrt (2 * (m : ℝ)))).sub_const (Real.sqrt 2 / 100)

private noncomputable def cCoeff : ℝ := 2 + (7 / 40 : ℝ) * millsR z0

private noncomputable def G_anti (z : ℝ) : ℝ :=
  cCoeff * Real.log (Phi z) + (millsR z) ^ 2 / 2 + (15 / 10000 : ℝ) * z

private lemma hasDerivAt_G_anti_u4 {z : ℝ} (hz : -1 / 50 ≤ z) :
    HasDerivAt G_anti (cCoeff * millsR z - (millsR z) ^ 2 * (z + millsR z) + 15 / 10000) z := by
  have hz1 : -1 ≤ z := by linarith
  have hphi_pos : 0 < Phi z := Phi_pos_u4 hz1
  have hd1 : HasDerivAt (fun t => cCoeff * Real.log (Phi t)) (cCoeff * millsR z) z := by
    have hlog := (hasDerivAt_Phi_u4 z).log (ne_of_gt hphi_pos)
    simpa [millsR] using hlog.const_mul cCoeff
  have hd2 : HasDerivAt (fun t => (millsR t) ^ 2 / 2) (-(millsR z) ^ 2 * (z + millsR z)) z := by
    have hdiv := ((hasDerivAt_millsR_u4 hz1).pow 2).div_const (2 : ℝ)
    refine hdiv.congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    ring
  have hd3 : HasDerivAt (fun t => (15 / 10000 : ℝ) * t) (15 / 10000) z := by
    simpa using (hasDerivAt_id z).const_mul (15 / 10000 : ℝ)
  have hsum : HasDerivAt G_anti
      (cCoeff * millsR z + -(millsR z) ^ 2 * (z + millsR z) + 15 / 10000) z :=
    (hd1.add hd2).add hd3
  exact hsum.congr_deriv (by ring)

set_option maxHeartbeats 600000 in
private lemma conditioning_term_bounds_u4 {m : ℕ} (hm : 10 ^ 24 ≤ m)
    (hbr : ∀ (n k' : ℕ) (p : ℝ),
      |(n : ℝ) - 2 * m| ≤ 40 * Real.sqrt m →
      |(k' : ℝ) - m| ≤ 40 * Real.sqrt m →
      (1 / 2 : ℝ) ≤ p → p ≤ 1 / 2 + 2 / Real.sqrt m →
      let z' := ((n : ℝ) * p - k') / Real.sqrt ((m : ℝ) / 2)
      (-1 / 50 : ℝ) ≤ z' → z' ≤ 26 →
      Real.sqrt ((m : ℝ) / 2) * (binomProb n p k' / binomTail n p k') ≤ millsR z' + 3 / 10000)
    {p : ℝ} (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 1 / 2 + (24 / 20 : ℝ) / Real.sqrt m)
    (s : ℕ) :
    let k := Nat.ceil ((m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m)
    let z := z_of_p m p
    let d := (s : ℝ) / Real.sqrt (2 * (m : ℝ))
    let T := ((k - s : ℕ) : ℝ) * (1 - p) *
      binomProb (2 * m - 1 - s) p (k - s) / binomTail (2 * m - 1 - s) p (k - s)
    T ≤ 2 * Real.sqrt m ∧
    T ≤ Real.sqrt ((m : ℝ) / 2) *
      (millsR z + (-millsR z * (z + millsR z)) * d + (7 / 40) * d ^ 2 + 5 / 10000) := by
  intro k z d T
  have hmR : (10 ^ 24 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsm : (10 ^ 12 : ℝ) ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hsm_pos : 0 < Real.sqrt m := by linarith
  have hsm_sq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
  have hsq2 := sqrt_two_bounds_u4
  have hs2m_eq : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt m :=
    Real.sqrt_mul (by norm_num) _
  have hshm_eq : Real.sqrt ((m : ℝ) / 2) = Real.sqrt m / Real.sqrt 2 :=
    Real.sqrt_div (by linarith) 2
  have hs2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := by positivity
  have hshm_pos : 0 < Real.sqrt ((m : ℝ) / 2) := by positivity
  have hshm_sq : Real.sqrt ((m : ℝ) / 2) ^ 2 = (m : ℝ) / 2 := Real.sq_sqrt (by linarith)
  have hshm_ge : (7 * 10 ^ 11 : ℝ) ≤ Real.sqrt ((m : ℝ) / 2) := by
    rw [hshm_eq, le_div_iff₀ (by linarith)]; nlinarith
  have hz_ge : z0 ≤ z := by
    dsimp [z, z_of_p, z0]
    have : 0 ≤ 2 * Real.sqrt (2 * (m : ℝ)) * (p - 1 / 2) := by
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  have hz_le : z ≤ z1 := by
    have h1 := z_of_p_p1_u4 (m := m) (by omega)
    rw [← h1]; dsimp [z, z_of_p]
    have : p - 1 / 2 ≤ (24 / 20 : ℝ) / Real.sqrt m := by linarith
    have hmul := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 * Real.sqrt (2 * (m : ℝ)) by positivity)
    linarith
  have hz_lo : (-1 / 50 : ℝ) ≤ z := le_trans z0_ge_u4 hz_ge
  have hz_hi : z ≤ 34 / 10 := by
    have : z1 ≤ 34 / 10 := by dsimp [z1]; linarith
    linarith
  have hd_nonneg : 0 ≤ d := by dsimp [d]; positivity
  have hk_ge : (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m ≤ (k : ℝ) := Nat.le_ceil _
  have hk_le : (k : ℝ) ≤ (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m by positivity)
    linarith
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by
    have : (24 / 20 : ℝ) / Real.sqrt m < 1 / 2 := by rw [div_lt_iff₀ hsm_pos]; linarith
    linarith
  have hp_hi2 : p ≤ 1 / 2 + 2 / Real.sqrt m := by
    have : (24 / 20 : ℝ) / Real.sqrt m ≤ 2 / Real.sqrt m :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hsm_pos)
    linarith
  by_cases hs_le : (s : ℝ) ≤ 30 * Real.sqrt m
  · -- Case 1: s ≤ 30 √m
    have hs_lt_k : s ≤ k := by
      have : (s : ℝ) ≤ (k : ℝ) := by nlinarith
      exact_mod_cast this
    have hs_lt_n : s ≤ 2 * m - 1 := by
      have : (s : ℝ) ≤ 2 * (m : ℝ) - 1 := by nlinarith
      have hn' : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
      rw [← hn'] at this; exact_mod_cast this
    set n' := 2 * m - 1 - s
    set k' := k - s
    have hn'_cast : (n' : ℝ) = 2 * (m : ℝ) - 1 - (s : ℝ) := by
      dsimp [n']
      rw [Nat.cast_sub hs_lt_n, Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
    have hk'_cast : (k' : ℝ) = (k : ℝ) - (s : ℝ) := by
      dsimp [k']; rw [Nat.cast_sub hs_lt_k]
    have hn'_abs : |(n' : ℝ) - 2 * m| ≤ 40 * Real.sqrt m := by
      rw [hn'_cast, abs_le]; constructor <;> linarith
    have hk'_abs : |(k' : ℝ) - m| ≤ 40 * Real.sqrt m := by
      rw [hk'_cast, abs_le]; constructor <;> linarith
    set z' := ((n' : ℝ) * p - (k' : ℝ)) / Real.sqrt ((m : ℝ) / 2)
    have hzd_diff : |z' - (z + d)| ≤ 1 / 10000 := by
      have hnum : (n' : ℝ) * p - (k' : ℝ) - (z + d) * Real.sqrt ((m : ℝ) / 2) =
          -(p + ((k : ℝ) - ((m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m)) + (p - 1 / 2) * (s : ℝ)) := by
        rw [hn'_cast, hk'_cast]
        have h1 : z * Real.sqrt ((m : ℝ) / 2) = 2 * (m : ℝ) * (p - 1 / 2) - (1 / 100 : ℝ) * Real.sqrt m := by
          dsimp [z, z_of_p]
          rw [hs2m_eq, hshm_eq]
          have h2ne : Real.sqrt 2 ≠ 0 := by linarith
          field_simp
          ring_nf
          rw [hsm_sq]
          ring
        have h2 : d * Real.sqrt ((m : ℝ) / 2) = (s : ℝ) / 2 := by
          dsimp [d]
          rw [hs2m_eq, hshm_eq]
          have h2ne : Real.sqrt 2 ≠ 0 := by linarith
          have hsmne : Real.sqrt m ≠ 0 := ne_of_gt hsm_pos
          field_simp
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [add_mul, h1, h2]
        ring
      have hps : (p - 1 / 2) * (s : ℝ) ≤ 36 := by
        have h1 : p - 1 / 2 ≤ (24 / 20 : ℝ) / Real.sqrt m := by linarith
        have h2 := mul_le_mul h1 hs_le (Nat.cast_nonneg s) (by positivity)
        have h3 : ((24 / 20 : ℝ) / Real.sqrt m) * (30 * Real.sqrt m) = 36 := by field_simp; ring
        linarith
      have hps0 : 0 ≤ (p - 1 / 2) * (s : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg s)
      have herr_abs : |(n' : ℝ) * p - (k' : ℝ) - (z + d) * Real.sqrt ((m : ℝ) / 2)| ≤ 40 := by
        rw [hnum, abs_neg, abs_le]
        constructor <;> linarith only [hp0, hp1, hk_ge, hk_le, hps, hps0]
      have hrew : z' - (z + d) =
          ((n' : ℝ) * p - (k' : ℝ) - (z + d) * Real.sqrt ((m : ℝ) / 2)) / Real.sqrt ((m : ℝ) / 2) := by
        dsimp [z']; field_simp
      rw [hrew, abs_div, abs_of_pos hshm_pos, div_le_iff₀ hshm_pos]
      linarith only [herr_abs, hshm_ge]
    have hz'_lo : (-1 / 50 : ℝ) ≤ z' := by
      have h1 := (abs_le.mp hzd_diff).1
      linarith only [h1, hz_ge, hd_nonneg, z0_bounds_u4.1]
    have hd_le : d ≤ 22 := by
      dsimp [d]; rw [div_le_iff₀ hs2m_pos, hs2m_eq]
      nlinarith only [hs_le, hsq2.1, hsm_pos]
    have hz'_hi : z' ≤ 26 := by
      have h1 := (abs_le.mp hzd_diff).2
      linarith only [h1, hz_hi, hd_le]
    have hbr_app := hbr n' k' p hn'_abs hk'_abs hp_lo hp_hi2 hz'_lo hz'_hi
    have hmr_z' : millsR z' ≤ millsR (z + d) + 1 / 10000 := by
      by_cases hcmp : z' ≤ z + d
      · have hl := millsR_lipschitz_le_u4 hz'_lo hcmp
        have hdiff := (abs_le.mp hzd_diff).1
        linarith
      · push Not at hcmp
        have ha := millsR_antitoneOn_u4 (Set.mem_Ici.mpr (by linarith : (-1 / 50 : ℝ) ≤ z + d))
          (Set.mem_Ici.mpr hz'_lo) (le_of_lt hcmp)
        linarith
    have htay := millsR_taylor_le_u4 hz_lo hd_nonneg
    have hcoeff : ((k' : ℝ) * (1 - p)) / ((m : ℝ) / 2) ≤ 1 + 1 / 10 ^ 10 := by
      rw [div_le_iff₀ (by linarith only [hmR])]
      have hkp : (k' : ℝ) * (1 - p) ≤ (k : ℝ) * (1 / 2) := by
        have hk'le : (k' : ℝ) ≤ (k : ℝ) := by rw [hk'_cast]; linarith only [Nat.cast_nonneg (α := ℝ) s]
        exact mul_le_mul hk'le (by linarith only [hp_lo]) (by linarith only [hp1]) (Nat.cast_nonneg k)
      have h1 : (1 / 100 : ℝ) * Real.sqrt m + 1 ≤ (m : ℝ) / 10 ^ 10 := by
        have hm_eq : (m : ℝ) = Real.sqrt m * Real.sqrt m := by rw [← sq, hsm_sq]
        nlinarith only [hm_eq, hsm]
      linarith only [hkp, h1, hk_le]
    have hT_eq : T = (((k' : ℝ) * (1 - p)) / ((m : ℝ) / 2)) * Real.sqrt ((m : ℝ) / 2) *
        (Real.sqrt ((m : ℝ) / 2) * (binomProb n' p k' / binomTail n' p k')) := by
      dsimp [T, n', k']
      have hshm_ne : Real.sqrt ((m : ℝ) / 2) ≠ 0 := ne_of_gt hshm_pos
      have hm_ne : (m : ℝ) ≠ 0 := by linarith
      have : Real.sqrt ((m : ℝ) / 2) * Real.sqrt ((m : ℝ) / 2) = (m : ℝ) / 2 := by
        rw [← sq, hshm_sq]
      field_simp
      rw [hshm_sq]
      ring
    have hratio_nonneg : 0 ≤ Real.sqrt ((m : ℝ) / 2) * (binomProb n' p k' / binomTail n' p k') := by
      refine mul_nonneg (le_of_lt hshm_pos) (div_nonneg (binomProb_nonneg_u4 (le_of_lt hp0) (le_of_lt hp1)) ?_)
      unfold binomTail
      exact Finset.sum_nonneg fun j _ => binomProb_nonneg_u4 (le_of_lt hp0) (le_of_lt hp1)
    have hcoeff_nonneg : 0 ≤ ((k' : ℝ) * (1 - p)) / ((m : ℝ) / 2) := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    have hRHS_val : millsR z + (-millsR z * (z + millsR z)) * d + (7 / 40) * d ^ 2 ≤ 86 := by
      have hrz : millsR z ≤ 808 / 1000 := by
        have := millsR_antitoneOn_u4 (Set.mem_Ici.mpr z0_ge_u4) (Set.mem_Ici.mpr hz_lo) hz_ge
        linarith [millsR_z0_bounds_u4.2]
      have hrz_pos : 0 < millsR z := millsR_pos_u4 (by linarith)
      have hneg : (-millsR z * (z + millsR z)) * d ≤ 0 := by
        have hz_add : 0 ≤ z + millsR z := z_add_millsR_nonneg_u4 hz_lo
        have hpos : 0 ≤ millsR z * (z + millsR z) * d :=
          mul_nonneg (mul_nonneg (le_of_lt hrz_pos) hz_add) hd_nonneg
        linarith only [hpos]
      nlinarith only [hrz, hrz_pos, hneg, hd_nonneg, hd_le]
    have hbound_inner : millsR z' + 3 / 10000 ≤
        millsR z + (-millsR z * (z + millsR z)) * d + (7 / 40) * d ^ 2 + 4 / 10000 := by
      linarith
    have hstep1 : T ≤ (1 + 1 / 10 ^ 10) * Real.sqrt ((m : ℝ) / 2) *
        (millsR z + (-millsR z * (z + millsR z)) * d + (7 / 40) * d ^ 2 + 4 / 10000) := by
      rw [hT_eq]
      have h1 : (((k' : ℝ) * (1 - p)) / ((m : ℝ) / 2)) * Real.sqrt ((m : ℝ) / 2) ≤
          (1 + 1 / 10 ^ 10) * Real.sqrt ((m : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hcoeff (le_of_lt hshm_pos)
      exact mul_le_mul h1 (le_trans hbr_app hbound_inner) hratio_nonneg (by positivity)
    have hbound2 : T ≤ Real.sqrt ((m : ℝ) / 2) *
        (millsR z + (-millsR z * (z + millsR z)) * d + (7 / 40) * d ^ 2 + 5 / 10000) := by
      have hinner_le : (1 + 1 / 10 ^ 10) *
          (millsR z + (-millsR z * (z + millsR z)) * d + (7 / 40) * d ^ 2 + 4 / 10000) ≤
          millsR z + (-millsR z * (z + millsR z)) * d + (7 / 40) * d ^ 2 + 5 / 10000 := by
        linarith only [hRHS_val]
      have hstep2 := mul_le_mul_of_nonneg_left hinner_le (le_of_lt hshm_pos)
      linarith only [hstep1, hstep2]
    have hbound1 : T ≤ 2 * Real.sqrt m := by
      have hrz' : millsR z' ≤ 1 := by
        have h1 := millsR_antitoneOn_u4 (Set.mem_Ici.mpr (by norm_num : (-1 / 50 : ℝ) ≤ -1 / 50))
          (Set.mem_Ici.mpr hz'_lo) hz'_lo
        have h2 : millsR (-1 / 50) ≤ 1 := by
          unfold millsR
          have hphi : (123 / 100 : ℝ) ≤ Phi (-1 / 50) := by
            linarith only [Phi_ge_on_neg_u4 (by norm_num : (-1 / 50 : ℝ) ≤ 0), sqrt_pi_div_two_gt_u4]
          rw [div_le_one (by linarith only [hphi])]
          linarith only [gpdf_le_one_u4 (-1 / 50), hphi]
        linarith only [h1, h2]
      have hT_le : T ≤ (1 + 1 / 10 ^ 10) * Real.sqrt ((m : ℝ) / 2) * (1 + 3 / 10000) := by
        rw [hT_eq]
        have h1 : (((k' : ℝ) * (1 - p)) / ((m : ℝ) / 2)) * Real.sqrt ((m : ℝ) / 2) ≤
            (1 + 1 / 10 ^ 10) * Real.sqrt ((m : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hcoeff (le_of_lt hshm_pos)
        exact mul_le_mul h1 (by linarith only [hbr_app, hrz']) hratio_nonneg (by positivity)
      have hshm_le : Real.sqrt ((m : ℝ) / 2) ≤ Real.sqrt m :=
        Real.sqrt_le_sqrt (by linarith only [hmR])
      linarith only [hT_le, hshm_le, hsm_pos]
    exact ⟨hbound1, hbound2⟩
  · -- Case 2: s > 30 √m
    push Not at hs_le
    have hd_ge : 21 ≤ d := by
      dsimp [d]; rw [le_div_iff₀ hs2m_pos, hs2m_eq]; nlinarith
    have hT_le_shm : T ≤ Real.sqrt ((m : ℝ) / 2) := by
      by_cases hsk : k ≤ s
      · have h0 : k - s = 0 := Nat.sub_eq_zero_of_le hsk
        dsimp [T]; rw [h0]; simp; positivity
      · push Not at hsk
        have hs_lt_n : s ≤ 2 * m - 1 := by
          have hk_lt_n : k ≤ 2 * m - 1 := by
            have : (k : ℝ) ≤ 2 * (m : ℝ) - 1 := by nlinarith only [hk_le, hmR, hsm, hsm_sq]
            have hn' : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
            rw [← hn'] at this; exact_mod_cast this
          omega
        set n' := 2 * m - 1 - s
        set k' := k - s
        have hn'_cast : (n' : ℝ) = 2 * (m : ℝ) - 1 - (s : ℝ) := by
          dsimp [n']
          rw [Nat.cast_sub hs_lt_n, Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
        have hk'_cast : (k' : ℝ) = (k : ℝ) - (s : ℝ) := by
          dsimp [k']; rw [Nat.cast_sub (le_of_lt hsk)]
        have hgap : 14 * Real.sqrt m ≤ (n' : ℝ) * p - (k' : ℝ) := by
          rw [hn'_cast, hk'_cast]
          have h1p : (49 / 100 : ℝ) ≤ 1 - p := by
            have : (24 / 20 : ℝ) / Real.sqrt m ≤ 1 / 100 := by
              rw [div_le_iff₀ hsm_pos]; linarith only [hsm]
            linarith only [hp_hi, this]
          have h2m : (m : ℝ) ≤ 2 * (m : ℝ) * p := by nlinarith only [hmR, hp_lo]
          have hps : (49 / 100 : ℝ) * (30 * Real.sqrt m) ≤ (1 - p) * (s : ℝ) :=
            mul_le_mul h1p (le_of_lt hs_le) (by positivity) (by linarith only [h1p])
          linarith only [h2m, hps, hk_le, hp1, hsm]
        have hfl_ge : (k' : ℝ) + 13 * Real.sqrt m ≤ (Nat.floor ((n' : ℝ) * p) : ℝ) := by
          have := Nat.sub_one_lt_floor ((n' : ℝ) * p)
          linarith only [this, hgap, hsm]
        have hk'_le_fl : k' ≤ Nat.floor ((n' : ℝ) * p) := by
          have : (k' : ℝ) ≤ (Nat.floor ((n' : ℝ) * p) : ℝ) := by linarith only [hfl_ge, hsm]
          exact_mod_cast this
        have hmono := binom_ratio_monotone_bound_u4 (n := n') (k := k') hp0 hp1 hk'_le_fl
        have hdenom_ge : 13 * Real.sqrt m ≤ ((Nat.floor ((n' : ℝ) * p) - k' + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub hk'_le_fl, Nat.cast_one]
          linarith only [hfl_ge]
        have hratio_le : binomProb n' p k' / binomTail n' p k' ≤ 1 / (13 * Real.sqrt m) :=
          le_trans hmono (one_div_le_one_div_of_le (by positivity) hdenom_ge)
        have hkp_le : (k' : ℝ) * (1 - p) ≤ (m : ℝ) := by
          have h1 : (k' : ℝ) ≤ (k : ℝ) := by rw [hk'_cast]; linarith only [Nat.cast_nonneg (α := ℝ) s]
          have h2 : (k : ℝ) ≤ 2 * (m : ℝ) := by nlinarith only [hk_le, hmR, hsm, hsm_sq]
          nlinarith only [h1, h2, hp_lo, hp1, Nat.cast_nonneg (α := ℝ) k']
        have hT_le : T ≤ (m : ℝ) * (1 / (13 * Real.sqrt m)) := by
          dsimp [T, n', k']
          rw [mul_div_assoc]
          exact mul_le_mul hkp_le hratio_le
            (div_nonneg (binomProb_nonneg_u4 (le_of_lt hp0) (le_of_lt hp1))
              (Finset.sum_nonneg fun j _ => binomProb_nonneg_u4 (le_of_lt hp0) (le_of_lt hp1)))
            (by linarith)
        have hsimp : (m : ℝ) * (1 / (13 * Real.sqrt m)) = Real.sqrt m / 13 := by
          have : (m : ℝ) / Real.sqrt m = Real.sqrt m := by
            rw [div_eq_iff (ne_of_gt hsm_pos), ← sq, hsm_sq]
          rw [mul_one_div, show 13 * Real.sqrt m = Real.sqrt m * 13 by ring, ← div_div, this]
        rw [hsimp] at hT_le
        have h13 : Real.sqrt m / 13 ≤ Real.sqrt ((m : ℝ) / 2) := by
          rw [hshm_eq, div_le_div_iff₀ (by norm_num) (by linarith only [hsq2.1])]; nlinarith only [hsq2.2, hsm_pos]
        exact le_trans hT_le h13
    have hpoly_ge : 1 ≤ millsR z + (-millsR z * (z + millsR z)) * d + (7 / 40) * d ^ 2 := by
      have h1 := millsR_mul_add_le_one_u4 hz_lo
      have h2 := millsR_pos_u4 (by linarith only [hz_lo] : -1 ≤ z)
      nlinarith only [h1, h2, hd_ge]
    have hshm_le : Real.sqrt ((m : ℝ) / 2) ≤ 2 * Real.sqrt m := by
      have := Real.sqrt_le_sqrt (show (m : ℝ) / 2 ≤ m by linarith only [hmR])
      linarith only [this, hsm_pos]
    exact ⟨le_trans hT_le_shm hshm_le, by nlinarith only [hT_le_shm, hpoly_ge, hshm_pos]⟩

set_option maxHeartbeats 800000 in
private lemma deriv_log_P_event_le_G_anti_u4 {m : ℕ} (hm : 10 ^ 24 ≤ m)
    (hbr : ∀ (n k' : ℕ) (p : ℝ),
      |(n : ℝ) - 2 * m| ≤ 40 * Real.sqrt m →
      |(k' : ℝ) - m| ≤ 40 * Real.sqrt m →
      (1 / 2 : ℝ) ≤ p → p ≤ 1 / 2 + 2 / Real.sqrt m →
      let z' := ((n : ℝ) * p - k') / Real.sqrt ((m : ℝ) / 2)
      (-1 / 50 : ℝ) ≤ z' → z' ≤ 26 →
      Real.sqrt ((m : ℝ) / 2) * (binomProb n p k' / binomTail n p k') ≤ millsR z' + 3 / 10000)
    {p : ℝ} (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 1 / 2 + (24 / 20 : ℝ) / Real.sqrt m) :
    let k := Nat.ceil ((m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m)
    deriv (fun q => Real.log (P_event_u4 (2 * m) k q) - (m : ℝ) * G_anti (z_of_p m q)) p ≤ 0 := by
  intro k
  have hmR : (10 ^ 24 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsm : (10 ^ 12 : ℝ) ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hsm_pos : 0 < Real.sqrt m := by linarith
  have hsm_sq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
  have hsq2 := sqrt_two_bounds_u4
  have hs2m_eq : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt m :=
    Real.sqrt_mul (by norm_num) _
  have hshm_eq : Real.sqrt ((m : ℝ) / 2) = Real.sqrt m / Real.sqrt 2 :=
    Real.sqrt_div (by linarith) 2
  have hs2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := by positivity
  have hshm_pos : 0 < Real.sqrt ((m : ℝ) / 2) := by positivity
  have hshm_sq : Real.sqrt ((m : ℝ) / 2) ^ 2 = (m : ℝ) / 2 := Real.sq_sqrt (by linarith)
  have hshm_ge : (7 * 10 ^ 11 : ℝ) ≤ Real.sqrt ((m : ℝ) / 2) := by
    rw [hshm_eq, le_div_iff₀ (by linarith)]; nlinarith
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by
    have : (24 / 20 : ℝ) / Real.sqrt m < 1 / 2 := by rw [div_lt_iff₀ hsm_pos]; linarith
    linarith
  have hp_hi2 : p ≤ 1 / 2 + 2 / Real.sqrt m := by
    have : (24 / 20 : ℝ) / Real.sqrt m ≤ 2 / Real.sqrt m :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hsm_pos)
    linarith
  have hk_ge : (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m ≤ (k : ℝ) := Nat.le_ceil _
  have hk_le : (k : ℝ) ≤ (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m by positivity)
    linarith
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hk_lt_n : k ≤ 2 * m - 1 := by
    have : (k : ℝ) ≤ 2 * (m : ℝ) - 1 := by nlinarith
    have hn' : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
    rw [← hn'] at this; exact_mod_cast this
  have hP_pos : 0 < P_event_u4 (2 * m) k p := P_event_pos_u4 hk_lt_n hp0 hp1
  set v0 : Fin (2 * m) := ⟨0, by omega⟩
  set z := z_of_p m p
  have hz_ge : z0 ≤ z := by
    dsimp [z, z_of_p, z0]
    have : 0 ≤ 2 * Real.sqrt (2 * (m : ℝ)) * (p - 1 / 2) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hz_le : z ≤ z1 := by
    have h1 := z_of_p_p1_u4 (m := m) (by omega)
    rw [← h1]; dsimp [z, z_of_p]
    have : p - 1 / 2 ≤ (24 / 20 : ℝ) / Real.sqrt m := by linarith
    have hmul := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 * Real.sqrt (2 * (m : ℝ)) by positivity)
    linarith
  have hz_lo : (-1 / 50 : ℝ) ≤ z := le_trans z0_ge_u4 hz_ge
  have hz_hi : z ≤ 34 / 10 := by
    have : z1 ≤ 34 / 10 := by dsimp [z1]; linarith
    linarith
  have hrz_pos : 0 < millsR z := millsR_pos_u4 (by linarith)
  have hrz_le_z0 : millsR z ≤ millsR z0 :=
    millsR_antitoneOn_u4 (Set.mem_Ici.mpr z0_ge_u4) (Set.mem_Ici.mpr hz_lo) hz_ge
  have hrz_le : millsR z ≤ 808 / 1000 := le_trans hrz_le_z0 millsR_z0_bounds_u4.2
  -- Helper: ratio bound for (2m - a, k - b) with a ∈ {1, 3}, b ∈ {0, 1, 2}
  have hratio_small : ∀ (a b : ℕ), a ≤ 3 → b ≤ 2 →
      Real.sqrt ((m : ℝ) / 2) * (binomProb (2 * m - a) p (k - b) / binomTail (2 * m - a) p (k - b)) ≤
        millsR z + 4 / 10000 := by
    intro a b ha hb
    have ha_le : a ≤ 2 * m := by omega
    have hb_le : b ≤ k := by omega
    have hna : ((2 * m - a : ℕ) : ℝ) = 2 * (m : ℝ) - (a : ℝ) := by
      rw [Nat.cast_sub ha_le]; push_cast; ring
    have hkb : ((k - b : ℕ) : ℝ) = (k : ℝ) - (b : ℝ) := by
      rw [Nat.cast_sub hb_le]
    have haR : (a : ℝ) ≤ 3 := by exact_mod_cast ha
    have hbR : (b : ℝ) ≤ 2 := by exact_mod_cast hb
    have hn_abs : |((2 * m - a : ℕ) : ℝ) - 2 * m| ≤ 40 * Real.sqrt m := by
      rw [hna, abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a]
    have hk_abs : |((k - b : ℕ) : ℝ) - m| ≤ 40 * Real.sqrt m := by
      rw [hkb, abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) b]
    set z' := (((2 * m - a : ℕ) : ℝ) * p - ((k - b : ℕ) : ℝ)) / Real.sqrt ((m : ℝ) / 2)
    have hzd : |z' - z| ≤ 1 / 10000 := by
      have h1 : z * Real.sqrt ((m : ℝ) / 2) = 2 * (m : ℝ) * (p - 1 / 2) - (1 / 100 : ℝ) * Real.sqrt m := by
        dsimp [z, z_of_p]; rw [hs2m_eq, hshm_eq]
        have h2ne : Real.sqrt 2 ≠ 0 := by linarith
        field_simp; ring_nf; rw [hsm_sq]; ring
      have hnum : ((2 * m - a : ℕ) : ℝ) * p - ((k - b : ℕ) : ℝ) - z * Real.sqrt ((m : ℝ) / 2) =
          -(a : ℝ) * p + (b : ℝ) - ((k : ℝ) - ((m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m)) := by
        rw [hna, hkb, h1]; ring
      have herr : |((2 * m - a : ℕ) : ℝ) * p - ((k - b : ℕ) : ℝ) - z * Real.sqrt ((m : ℝ) / 2)| ≤ 6 := by
        rw [hnum, abs_le]
        have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        constructor <;> nlinarith only [ha0, haR, hb0, hbR, hp0, hp1, hk_ge, hk_le]
      have hrew : z' - z =
          (((2 * m - a : ℕ) : ℝ) * p - ((k - b : ℕ) : ℝ) - z * Real.sqrt ((m : ℝ) / 2)) /
            Real.sqrt ((m : ℝ) / 2) := by
        dsimp [z']; field_simp
      rw [hrew, abs_div, abs_of_pos hshm_pos, div_le_iff₀ hshm_pos]
      linarith only [herr, hshm_ge]
    have hz'_lo : (-1 / 50 : ℝ) ≤ z' := by linarith only [(abs_le.mp hzd).1, hz_ge, z0_bounds_u4.1]
    have hz'_hi : z' ≤ 26 := by linarith only [(abs_le.mp hzd).2, hz_hi]
    have hbr_a := hbr (2 * m - a) (k - b) p hn_abs hk_abs hp_lo hp_hi2 hz'_lo hz'_hi
    have hmr : millsR z' ≤ millsR z + 1 / 10000 := by
      by_cases hcmp : z' ≤ z
      · linarith [millsR_lipschitz_le_u4 hz'_lo hcmp, (abs_le.mp hzd).1]
      · push Not at hcmp
        have := millsR_antitoneOn_u4 (Set.mem_Ici.mpr hz_lo) (Set.mem_Ici.mpr hz'_lo) (le_of_lt hcmp)
        linarith
    linarith
  -- Step 1: First moment bound on D = bdryCount_u4 / √(2m)
  set S1 := ∑ x : EdgeIdx_u4 (2 * m) → Bool,
    if minDegEvent_u4 (2 * m) k x then
      bernWeight_u4 p x * ((bdryCount_u4 (2 * m) k v0 x : ℝ) / Real.sqrt (2 * (m : ℝ)))
    else 0
  have hS1_bound : S1 ≤ P_event_u4 (2 * m) k p * (millsR z + 5 / 10000) := by
    have h1 := first_moment_bdryCount_u4 (n := 2 * m) (k := k) hp0 hp1 v0
    have htail_pos : 0 < binomTail (2 * m - 1) p k := by
      unfold binomTail
      have hmem : k ∈ (Finset.range (2 * m - 1 + 1)).filter (k ≤ ·) := by
        rw [Finset.mem_filter, Finset.mem_range]; omega
      have hterm_pos : 0 < binomProb (2 * m - 1) p k := by
        unfold binomProb
        have hc : (0 : ℝ) < ((2 * m - 1).choose k : ℝ) := by
          exact_mod_cast Nat.choose_pos hk_lt_n
        have h1p : 0 < 1 - p := by linarith
        positivity
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (f := fun j => binomProb (2 * m - 1) p j)
          (fun j _ => binomProb_nonneg_u4 (le_of_lt hp0) (le_of_lt hp1)) hmem)
    have h1_div : (∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (bdryCount_u4 (2 * m) k v0 x : ℝ) else 0) ≤
        (k : ℝ) * P_event_u4 (2 * m) k p * (binomProb (2 * m - 1) p k / binomTail (2 * m - 1) p k) := by
      rw [mul_div_assoc', le_div_iff₀ htail_pos]; exact h1
    have hS1_eq : S1 = (∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (bdryCount_u4 (2 * m) k v0 x : ℝ) else 0) /
        Real.sqrt (2 * (m : ℝ)) := by
      dsimp [S1]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hS1_eq, div_le_iff₀ hs2m_pos]
    have hr1 := hratio_small 1 0 (by omega) (by omega)
    simp only [Nat.sub_zero] at hr1
    have hkm : (k : ℝ) / Real.sqrt (2 * (m : ℝ)) ≤ (1 + 1 / 10 ^ 10) * Real.sqrt ((m : ℝ) / 2) := by
      rw [div_le_iff₀ hs2m_pos, hs2m_eq, hshm_eq]
      have hmul : Real.sqrt m / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt m) = (m : ℝ) := by
        have h2ne : Real.sqrt 2 ≠ 0 := by linarith
        field_simp; exact hsm_sq
      rw [mul_assoc, hmul]
      have : (1 / 100 : ℝ) * Real.sqrt m + 1 ≤ (m : ℝ) / 10 ^ 10 := by
        have : (m : ℝ) = Real.sqrt m * Real.sqrt m := by rw [← sq, hsm_sq]
        nlinarith
      linarith
    have hdiv_nonneg : 0 ≤ binomProb (2 * m - 1) p k / binomTail (2 * m - 1) p k :=
      div_nonneg (binomProb_nonneg_u4 (le_of_lt hp0) (le_of_lt hp1)) (le_of_lt htail_pos)
    have hstep : (k : ℝ) * P_event_u4 (2 * m) k p * (binomProb (2 * m - 1) p k / binomTail (2 * m - 1) p k) ≤
        P_event_u4 (2 * m) k p * ((1 + 1 / 10 ^ 10) * (millsR z + 4 / 10000)) * Real.sqrt (2 * (m : ℝ)) := by
      have hkm' : (k : ℝ) ≤ (1 + 1 / 10 ^ 10) * Real.sqrt ((m : ℝ) / 2) * Real.sqrt (2 * (m : ℝ)) := by
        rwa [div_le_iff₀ hs2m_pos] at hkm
      have ha : (k : ℝ) * (binomProb (2 * m - 1) p k / binomTail (2 * m - 1) p k) ≤
          (1 + 1 / 10 ^ 10) * (Real.sqrt ((m : ℝ) / 2) *
            (binomProb (2 * m - 1) p k / binomTail (2 * m - 1) p k)) * Real.sqrt (2 * (m : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hkm' hdiv_nonneg
        linarith
      have hb : (1 + 1 / 10 ^ 10) * (Real.sqrt ((m : ℝ) / 2) *
          (binomProb (2 * m - 1) p k / binomTail (2 * m - 1) p k)) * Real.sqrt (2 * (m : ℝ)) ≤
          (1 + 1 / 10 ^ 10) * (millsR z + 4 / 10000) * Real.sqrt (2 * (m : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hr1 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 10 ^ 10)
        exact mul_le_mul_of_nonneg_right this (le_of_lt hs2m_pos)
      have hc := mul_le_mul_of_nonneg_left (le_trans ha hb) (le_of_lt hP_pos)
      linarith
    have hnum : (1 + 1 / 10 ^ 10) * (millsR z + 4 / 10000) ≤ millsR z + 5 / 10000 := by linarith
    have hfin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (le_of_lt hP_pos)) (le_of_lt hs2m_pos)
    linarith
  -- Step 2: Crude bound on E[deg v0 | A] and E[deg*(deg-1) | A]
  have hdeg_crude : (∑ x : EdgeIdx_u4 (2 * m) → Bool,
      if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (degBool_u4 x v0 : ℝ) else 0) ≤
      P_event_u4 (2 * m) k p * ((m : ℝ) + 8 * Real.sqrt m) := by
    have hvc := vertex_conditioning_identity_u4 (n := 2 * m) (k := k) (by omega) hp0 hp1 v0
    have hcrude_sum : (∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then
          bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) - ((2 * m - 1 : ℕ) : ℝ) * p)
        else 0) ≤ P_event_u4 (2 * m) k p * (5 * Real.sqrt m) := by
      rw [hvc]
      have hpw : ∀ x : EdgeIdx_u4 (2 * m) → Bool,
          (if minDegEvent_u4 (2 * m) k x then
            bernWeight_u4 p x *
              ((1 - p) * (bdryCount_u4 (2 * m) k v0 x : ℝ) +
                ((k - bdryCount_u4 (2 * m) k v0 x : ℕ) : ℝ) * (1 - p) *
                  binomProb (2 * m - 1 - bdryCount_u4 (2 * m) k v0 x) p (k - bdryCount_u4 (2 * m) k v0 x) /
                  binomTail (2 * m - 1 - bdryCount_u4 (2 * m) k v0 x) p (k - bdryCount_u4 (2 * m) k v0 x))
          else 0) ≤
          (if minDegEvent_u4 (2 * m) k x then
            bernWeight_u4 p x * ((bdryCount_u4 (2 * m) k v0 x : ℝ) / Real.sqrt (2 * (m : ℝ)) * Real.sqrt (2 * (m : ℝ)) + 2 * Real.sqrt m)
          else 0) := by
        intro x; split_ifs with hx
        · refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg_u4 (le_of_lt hp0) (le_of_lt hp1) x)
          have hT1 := (conditioning_term_bounds_u4 hm hbr hp_lo hp_hi (bdryCount_u4 (2 * m) k v0 x)).1
          have hs1 : (1 - p) * (bdryCount_u4 (2 * m) k v0 x : ℝ) ≤ (bdryCount_u4 (2 * m) k v0 x : ℝ) := by
            nlinarith only [hp0, Nat.cast_nonneg (α := ℝ) (bdryCount_u4 (2 * m) k v0 x)]
          have hdiv : (bdryCount_u4 (2 * m) k v0 x : ℝ) / Real.sqrt (2 * (m : ℝ)) * Real.sqrt (2 * (m : ℝ)) =
              (bdryCount_u4 (2 * m) k v0 x : ℝ) := div_mul_cancel₀ _ (ne_of_gt hs2m_pos)
          linarith only [hT1, hs1, hdiv]
        · exact le_rfl
      have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpw x
      have hsplit : (∑ x : EdgeIdx_u4 (2 * m) → Bool,
          if minDegEvent_u4 (2 * m) k x then
            bernWeight_u4 p x * ((bdryCount_u4 (2 * m) k v0 x : ℝ) / Real.sqrt (2 * (m : ℝ)) * Real.sqrt (2 * (m : ℝ)) + 2 * Real.sqrt m)
          else 0) =
          S1 * Real.sqrt (2 * (m : ℝ)) + P_event_u4 (2 * m) k p * (2 * Real.sqrt m) := by
        dsimp [S1, P_event_u4]
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      rw [hsplit] at hsum_le
      have hS1_2 : S1 * Real.sqrt (2 * (m : ℝ)) ≤ P_event_u4 (2 * m) k p * (3 * Real.sqrt m) := by
        have h1 : millsR z + 5 / 10000 ≤ 1 := by linarith only [hrz_le]
        have h2 : S1 ≤ P_event_u4 (2 * m) k p * 1 :=
          le_trans hS1_bound (mul_le_mul_of_nonneg_left h1 (le_of_lt hP_pos))
        have h3 : Real.sqrt (2 * (m : ℝ)) ≤ 3 * Real.sqrt m := by
          rw [hs2m_eq]; nlinarith only [hsq2.2, hsm_pos]
        nlinarith only [h2, h3, hP_pos, hs2m_pos]
      linarith only [hsum_le, hS1_2]
    have hsplit_deg : (∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (degBool_u4 x v0 : ℝ) else 0) =
        (∑ x : EdgeIdx_u4 (2 * m) → Bool,
          if minDegEvent_u4 (2 * m) k x then
            bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) - ((2 * m - 1 : ℕ) : ℝ) * p)
          else 0) +
        P_event_u4 (2 * m) k p * (((2 * m - 1 : ℕ) : ℝ) * p) := by
      unfold P_event_u4
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    have hnp_le : ((2 * m - 1 : ℕ) : ℝ) * p ≤ (m : ℝ) + 3 * Real.sqrt m := by
      have hn' : ((2 * m - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; linarith only []
      have h2mp : 2 * (m : ℝ) * p ≤ (m : ℝ) + (12 / 5 : ℝ) * Real.sqrt m := by
        have h1 : 2 * (m : ℝ) * (1 / 2 + (24 / 20 : ℝ) / Real.sqrt m) =
            (m : ℝ) + (12 / 5 : ℝ) * Real.sqrt m := by
          have hsm_ne : Real.sqrt m ≠ 0 := ne_of_gt hsm_pos
          field_simp
          nlinarith only [hsm_sq]
        nlinarith only [hp_hi, h1, hmR]
      nlinarith only [hn', h2mp, hp0, hsm_pos]
    rw [hsplit_deg]
    nlinarith only [hcrude_sum, hnp_le, hP_pos]
  have hdeg2_crude : (∑ x : EdgeIdx_u4 (2 * m) → Bool,
      if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) * ((degBool_u4 x v0 : ℝ) - 1)) else 0) ≤
      P_event_u4 (2 * m) k p * ((m : ℝ) ^ 2 + 24 * (m : ℝ) * Real.sqrt m) := by
    have hpw : ∀ x : EdgeIdx_u4 (2 * m) → Bool,
        (if minDegEvent_u4 (2 * m) k x then
          bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) * ((degBool_u4 x v0 : ℝ) - 1))
        else 0) ≤
        (if minDegEvent_u4 (2 * m) k x then
          bernWeight_u4 p x * ((3 * (m : ℝ) - 2) * (degBool_u4 x v0 : ℝ) - (m : ℝ) * (2 * (m : ℝ) - 1))
        else 0) := by
      intro x; split_ifs with hx
      · refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg_u4 (le_of_lt hp0) (le_of_lt hp1) x)
        have hd_ge : (m : ℝ) ≤ (degBool_u4 x v0 : ℝ) := by
          have hkx : k ≤ degBool_u4 x v0 := hx v0
          have : (k : ℝ) ≤ (degBool_u4 x v0 : ℝ) := by exact_mod_cast hkx
          linarith
        have hd_le : (degBool_u4 x v0 : ℝ) ≤ 2 * (m : ℝ) - 1 := by
          have h1 : degBool_u4 x v0 ≤ 2 * m - 1 := by
            unfold degBool_u4
            calc ((incEdges_u4 (2 * m) v0).filter fun e => x e = true).card
                ≤ (incEdges_u4 (2 * m) v0).card := Finset.card_filter_le _ _
              _ = 2 * m - 1 := card_incEdges_u4 (2 * m) v0
          have h2 : (degBool_u4 x v0 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := by exact_mod_cast h1
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)] at h2; push_cast at h2; linarith
        nlinarith
      · exact le_rfl
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpw x
    have hsplit : (∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then
          bernWeight_u4 p x * ((3 * (m : ℝ) - 2) * (degBool_u4 x v0 : ℝ) - (m : ℝ) * (2 * (m : ℝ) - 1))
        else 0) =
        (3 * (m : ℝ) - 2) * (∑ x : EdgeIdx_u4 (2 * m) → Bool,
          if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (degBool_u4 x v0 : ℝ) else 0) -
        ((m : ℝ) * (2 * (m : ℝ) - 1)) * P_event_u4 (2 * m) k p := by
      unfold P_event_u4
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hsplit] at hsum
    have h3m : 0 ≤ 3 * (m : ℝ) - 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdeg_crude h3m
    have hquad : (3 * (m : ℝ) - 2) * ((m : ℝ) + 8 * Real.sqrt m) - (m : ℝ) * (2 * (m : ℝ) - 1) ≤
        (m : ℝ) ^ 2 + 24 * (m : ℝ) * Real.sqrt m := by nlinarith
    have hfin := mul_le_mul_of_nonneg_left hquad (le_of_lt hP_pos)
    linarith
  -- Step 3: Second moment bound on D^2
  set S2 := ∑ x : EdgeIdx_u4 (2 * m) → Bool,
    if minDegEvent_u4 (2 * m) k x then
      bernWeight_u4 p x * ((bdryCount_u4 (2 * m) k v0 x : ℝ) / Real.sqrt (2 * (m : ℝ))) ^ 2
    else 0
  have hS2_bound : S2 ≤ P_event_u4 (2 * m) k p * ((millsR z) ^ 2 + 1 / 1000) := by
    set R := (millsR z + 4 / 10000) / Real.sqrt ((m : ℝ) / 2)
    have hR0 : 0 ≤ R := by dsimp [R]; positivity
    have hRb0 : binomProb (2 * m - 3) p (k - 1) / binomTail (2 * m - 3) p (k - 1) ≤ R := by
      dsimp [R]; rw [le_div_iff₀ hshm_pos, mul_comm]
      exact hratio_small 3 1 (by omega) (by omega)
    have hRb1 : binomProb (2 * m - 3) p (k - 2) / binomTail (2 * m - 3) p (k - 2) ≤ R := by
      dsimp [R]; rw [le_div_iff₀ hshm_pos, mul_comm]
      exact hratio_small 3 2 (by omega) (by omega)
    have h2m := second_moment_bdryCount_u4 (n := 2 * m) (k := k) hk2 hp0 hp1 hR0 v0 hRb0 hRb1
    have hS2_eq : S2 = (∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (bdryCount_u4 (2 * m) k v0 x : ℝ) ^ 2 else 0) /
        (2 * (m : ℝ)) := by
      dsimp [S2]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [div_pow, Real.sq_sqrt (by linarith)]; ring
      · simp
    have hS1_eq' : (∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * (bdryCount_u4 (2 * m) k v0 x : ℝ) else 0) /
        (2 * (m : ℝ)) = S1 / Real.sqrt (2 * (m : ℝ)) := by
      dsimp [S1]; rw [Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · field_simp; rw [Real.sq_sqrt (by linarith only [hmR])]; ring
      · simp
    have hdiv := div_le_div_of_nonneg_right h2m (show (0 : ℝ) ≤ 2 * (m : ℝ) by linarith)
    rw [← hS2_eq, add_div, hS1_eq'] at hdiv
    have hterm1 : S1 / Real.sqrt (2 * (m : ℝ)) ≤ P_event_u4 (2 * m) k p * (1 / 10 ^ 10) := by
      rw [div_le_iff₀ hs2m_pos]
      have h1 : millsR z + 5 / 10000 ≤ 1 := by linarith
      have h2 : S1 ≤ P_event_u4 (2 * m) k p * 1 :=
        le_trans hS1_bound (mul_le_mul_of_nonneg_left h1 (le_of_lt hP_pos))
      have h3 : (1 : ℝ) ≤ (1 / 10 ^ 10) * Real.sqrt (2 * (m : ℝ)) := by
        rw [hs2m_eq]; nlinarith
      nlinarith
    have hterm2 : R ^ 2 * (∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) * ((degBool_u4 x v0 : ℝ) - 1)) else 0) /
        (2 * (m : ℝ)) ≤ P_event_u4 (2 * m) k p * ((millsR z) ^ 2 + 9 / 10000) := by
      have hmul := mul_le_mul_of_nonneg_left hdeg2_crude (sq_nonneg R)
      have hdiv2 := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 2 * (m : ℝ) by linarith)
      have hR2_eq : R ^ 2 * ((m : ℝ) ^ 2 + 24 * (m : ℝ) * Real.sqrt m) / (2 * (m : ℝ)) =
          (millsR z + 4 / 10000) ^ 2 * (1 + 24 / Real.sqrt m) := by
        dsimp [R]
        rw [div_pow, hshm_sq]
        have hsm_ne : Real.sqrt m ≠ 0 := ne_of_gt hsm_pos
        have hm_ne : (m : ℝ) ≠ 0 := by linarith
        field_simp
        ring_nf
        rw [hsm_sq]
      have hrew : R ^ 2 * (P_event_u4 (2 * m) k p * ((m : ℝ) ^ 2 + 24 * (m : ℝ) * Real.sqrt m)) / (2 * (m : ℝ)) =
          P_event_u4 (2 * m) k p * (R ^ 2 * ((m : ℝ) ^ 2 + 24 * (m : ℝ) * Real.sqrt m) / (2 * (m : ℝ))) := by
        ring
      rw [hrew, hR2_eq] at hdiv2
      have h24 : 24 / Real.sqrt m ≤ 1 / 10 ^ 10 := by rw [div_le_iff₀ hsm_pos]; linarith only [hsm]
      have h24_0 : 0 ≤ 24 / Real.sqrt m := by positivity
      have hnum : (millsR z + 4 / 10000) ^ 2 * (1 + 24 / Real.sqrt m) ≤ (millsR z) ^ 2 + 9 / 10000 := by
        nlinarith only [hrz_pos, hrz_le, h24, h24_0]
      exact le_trans hdiv2 (mul_le_mul_of_nonneg_left hnum (le_of_lt hP_pos))
    linarith
  -- Step 4: Combine into the derivative bound
  have hcond_bound : (∑ x : EdgeIdx_u4 (2 * m) → Bool,
      if minDegEvent_u4 (2 * m) k x then
        bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) - ((2 * m - 1 : ℕ) : ℝ) * p)
      else 0) ≤
      P_event_u4 (2 * m) k p * Real.sqrt ((m : ℝ) / 2) *
        (cCoeff * millsR z - (millsR z) ^ 2 * (z + millsR z) + 12 / 10000) := by
    rw [vertex_conditioning_identity_u4 (n := 2 * m) (k := k) (by omega) hp0 hp1 v0]
    have hpw : ∀ x : EdgeIdx_u4 (2 * m) → Bool,
        (if minDegEvent_u4 (2 * m) k x then
          bernWeight_u4 p x *
            ((1 - p) * (bdryCount_u4 (2 * m) k v0 x : ℝ) +
              ((k - bdryCount_u4 (2 * m) k v0 x : ℕ) : ℝ) * (1 - p) *
                binomProb (2 * m - 1 - bdryCount_u4 (2 * m) k v0 x) p (k - bdryCount_u4 (2 * m) k v0 x) /
                binomTail (2 * m - 1 - bdryCount_u4 (2 * m) k v0 x) p (k - bdryCount_u4 (2 * m) k v0 x))
        else 0) ≤
        (if minDegEvent_u4 (2 * m) k x then
          bernWeight_u4 p x * (Real.sqrt ((m : ℝ) / 2) *
            (millsR z + (1 - millsR z * (z + millsR z)) *
              ((bdryCount_u4 (2 * m) k v0 x : ℝ) / Real.sqrt (2 * (m : ℝ))) +
              (7 / 40) * ((bdryCount_u4 (2 * m) k v0 x : ℝ) / Real.sqrt (2 * (m : ℝ))) ^ 2 +
              5 / 10000))
        else 0) := by
      intro x; split_ifs with hx
      · refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg_u4 (le_of_lt hp0) (le_of_lt hp1) x)
        have hT2 := (conditioning_term_bounds_u4 hm hbr hp_lo hp_hi (bdryCount_u4 (2 * m) k v0 x)).2
        have h1p : (1 - p) * (bdryCount_u4 (2 * m) k v0 x : ℝ) ≤
            Real.sqrt ((m : ℝ) / 2) * ((bdryCount_u4 (2 * m) k v0 x : ℝ) / Real.sqrt (2 * (m : ℝ))) := by
          have heq : Real.sqrt ((m : ℝ) / 2) * ((bdryCount_u4 (2 * m) k v0 x : ℝ) / Real.sqrt (2 * (m : ℝ))) =
              (1 / 2 : ℝ) * (bdryCount_u4 (2 * m) k v0 x : ℝ) := by
            rw [hs2m_eq, hshm_eq]
            have h2ne : Real.sqrt 2 ≠ 0 := by linarith
            have hsmne : Real.sqrt m ≠ 0 := ne_of_gt hsm_pos
            field_simp
            rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            ring
          rw [heq]
          nlinarith only [hp_lo, Nat.cast_nonneg (α := ℝ) (bdryCount_u4 (2 * m) k v0 x)]
        linarith only [hT2, h1p]
      · exact le_rfl
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpw x
    have hsplit : (∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then
          bernWeight_u4 p x * (Real.sqrt ((m : ℝ) / 2) *
            (millsR z + (1 - millsR z * (z + millsR z)) *
              ((bdryCount_u4 (2 * m) k v0 x : ℝ) / Real.sqrt (2 * (m : ℝ))) +
              (7 / 40) * ((bdryCount_u4 (2 * m) k v0 x : ℝ) / Real.sqrt (2 * (m : ℝ))) ^ 2 +
              5 / 10000))
        else 0) =
        Real.sqrt ((m : ℝ) / 2) *
          (P_event_u4 (2 * m) k p * (millsR z + 5 / 10000) +
           (1 - millsR z * (z + millsR z)) * S1 + (7 / 40) * S2) := by
      dsimp [P_event_u4, S1, S2]
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hsplit] at hsum
    have h1m_nonneg : 0 ≤ 1 - millsR z * (z + millsR z) := by linarith [millsR_mul_add_le_one_u4 hz_lo]
    have hS1_m := mul_le_mul_of_nonneg_left hS1_bound h1m_nonneg
    have hS2_m := mul_le_mul_of_nonneg_left hS2_bound (by norm_num : (0 : ℝ) ≤ 7 / 40)
    have halg : (millsR z + 5 / 10000) +
        (1 - millsR z * (z + millsR z)) * (millsR z + 5 / 10000) +
        (7 / 40) * ((millsR z) ^ 2 + 1 / 1000) ≤
        cCoeff * millsR z - (millsR z) ^ 2 * (z + millsR z) + 12 / 10000 := by
      dsimp [cCoeff]
      have hsq_le : (millsR z) ^ 2 ≤ millsR z0 * millsR z := by nlinarith only [hrz_pos, hrz_le_z0]
      have h1m_le : 1 - millsR z * (z + millsR z) ≤ 1 := by
        have hz_add : 0 ≤ z + millsR z := z_add_millsR_nonneg_u4 hz_lo
        nlinarith only [hrz_pos, hz_add]
      nlinarith only [hsq_le, h1m_le]
    have hcomb : P_event_u4 (2 * m) k p * (millsR z + 5 / 10000) +
        (1 - millsR z * (z + millsR z)) * S1 + (7 / 40) * S2 ≤
        P_event_u4 (2 * m) k p * (cCoeff * millsR z - (millsR z) ^ 2 * (z + millsR z) + 12 / 10000) := by
      have := mul_le_mul_of_nonneg_left halg (le_of_lt hP_pos)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hshm_pos)
    linarith
  -- Step 5: Compute the derivative of `log P - m * G_anti (z_of_p m)`
  have hd_log := hasDerivAt_log_P_event_u4 (m := m) (k := k) hp0 hp1 hP_pos v0
  have hd_G := ((hasDerivAt_G_anti_u4 hz_lo).comp p (hasDerivAt_z_of_p_u4 m p)).const_mul (m : ℝ)
  have hd_diff : HasDerivAt (fun q => Real.log (P_event_u4 (2 * m) k q) - (m : ℝ) * G_anti (z_of_p m q)) _ p :=
    hd_log.sub hd_G
  rw [hd_diff.deriv]
  have hp1p : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hdiv_le : (((m : ℝ) / (p * (1 - p))) *
      (∑ x : EdgeIdx_u4 (2 * m) → Bool,
        if minDegEvent_u4 (2 * m) k x then
          bernWeight_u4 p x * ((degBool_u4 x v0 : ℝ) - ((2 * m - 1 : ℕ) : ℝ) * p)
        else 0) / P_event_u4 (2 * m) k p) ≤
      ((m : ℝ) / (p * (1 - p))) * Real.sqrt ((m : ℝ) / 2) *
        (cCoeff * millsR z - (millsR z) ^ 2 * (z + millsR z) + 12 / 10000) := by
    rw [div_le_iff₀ hP_pos]
    have := mul_le_mul_of_nonneg_left hcond_bound (show (0 : ℝ) ≤ (m : ℝ) / (p * (1 - p)) by positivity)
    linarith
  have hinv_p : 1 / (p * (1 - p)) ≤ 4 * (1 + 10 / (m : ℝ)) := by
    rw [div_le_iff₀ hp1p]
    have h1 : (p - 1 / 2) ^ 2 ≤ 2 / (m : ℝ) := by
      have ha : p - 1 / 2 ≤ (24 / 20 : ℝ) / Real.sqrt m := by linarith
      have hb : 0 ≤ p - 1 / 2 := by linarith
      have hsq : (p - 1 / 2) ^ 2 ≤ ((24 / 20 : ℝ) / Real.sqrt m) ^ 2 := pow_le_pow_left₀ hb ha 2
      rw [div_pow, hsm_sq] at hsq
      have : (24 / 20 : ℝ) ^ 2 / (m : ℝ) ≤ 2 / (m : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (by linarith)
      linarith
    have h2 : p * (1 - p) = 1 / 4 - (p - 1 / 2) ^ 2 := by ring
    rw [h2]
    have hmul1 : 4 * (1 + 10 / (m : ℝ)) * (1 / 4 - 2 / (m : ℝ)) ≤
        4 * (1 + 10 / (m : ℝ)) * (1 / 4 - (p - 1 / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)
    have hmul2 : (1 : ℝ) ≤ 4 * (1 + 10 / (m : ℝ)) * (1 / 4 - 2 / (m : ℝ)) := by
      have h80 : (80 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith only [hmR])]
        nlinarith only [hmR]
      have hrew : 4 * (1 + 10 / (m : ℝ)) * (1 / 4 - 2 / (m : ℝ)) =
          1 + 2 / (m : ℝ) - 80 / ((m : ℝ) ^ 2) := by
        have hm_ne : (m : ℝ) ≠ 0 := by linarith only [hmR]
        field_simp; ring
      linarith only [hrew, h80]
    exact le_trans hmul2 hmul1
  have h4shm : 4 * Real.sqrt ((m : ℝ) / 2) = 2 * Real.sqrt (2 * (m : ℝ)) := by
    rw [hs2m_eq, hshm_eq]
    have h2ne : Real.sqrt 2 ≠ 0 := by linarith
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hval_le : cCoeff * millsR z - (millsR z) ^ 2 * (z + millsR z) + 12 / 10000 ≤ 3 := by
    dsimp [cCoeff]
    have h1 : millsR z0 ≤ 808 / 1000 := millsR_z0_bounds_u4.2
    have h2 : 0 ≤ (millsR z) ^ 2 * (z + millsR z) := mul_nonneg (sq_nonneg _) (z_add_millsR_nonneg_u4 hz_lo)
    nlinarith only [h1, h2, hrz_pos, hrz_le]
  have hval_nonneg : 0 ≤ cCoeff * millsR z - (millsR z) ^ 2 * (z + millsR z) + 12 / 10000 := by
    have h1 := millsR_mul_add_le_one_u4 hz_lo
    dsimp [cCoeff]
    have h2 : 0 < millsR z0 := millsR_pos_u4 (by linarith only [z0_ge_u4])
    nlinarith only [h1, h2, hrz_pos]
  have hstep : ((m : ℝ) / (p * (1 - p))) * Real.sqrt ((m : ℝ) / 2) *
      (cCoeff * millsR z - (millsR z) ^ 2 * (z + millsR z) + 12 / 10000) ≤
      (m : ℝ) * (2 * Real.sqrt (2 * (m : ℝ))) *
        (cCoeff * millsR z - (millsR z) ^ 2 * (z + millsR z) + 15 / 10000) := by
    have ha : ((m : ℝ) / (p * (1 - p))) * Real.sqrt ((m : ℝ) / 2) ≤
        (m : ℝ) * (2 * Real.sqrt (2 * (m : ℝ))) * (1 + 10 / (m : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hinv_p (show (0 : ℝ) ≤ (m : ℝ) * Real.sqrt ((m : ℝ) / 2) by positivity)
      have h2 : (m : ℝ) * Real.sqrt ((m : ℝ) / 2) * (1 / (p * (1 - p))) =
          ((m : ℝ) / (p * (1 - p))) * Real.sqrt ((m : ℝ) / 2) := by ring
      have h3 : (m : ℝ) * Real.sqrt ((m : ℝ) / 2) * (4 * (1 + 10 / (m : ℝ))) =
          (m : ℝ) * (4 * Real.sqrt ((m : ℝ) / 2)) * (1 + 10 / (m : ℝ)) := by ring
      rw [h2, h3, h4shm] at h1
      exact h1
    have hb := mul_le_mul_of_nonneg_right ha hval_nonneg
    have hc : (1 + 10 / (m : ℝ)) * (cCoeff * millsR z - (millsR z) ^ 2 * (z + millsR z) + 12 / 10000) ≤
        cCoeff * millsR z - (millsR z) ^ 2 * (z + millsR z) + 15 / 10000 := by
      have h10 : 10 / (m : ℝ) ≤ 1 / 10000 := by rw [div_le_iff₀ (by linarith only [hmR])]; linarith only [hmR]
      have h10_0 : 0 ≤ 10 / (m : ℝ) := by positivity
      nlinarith only [h10, h10_0, hval_le, hval_nonneg]
    have hd := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ (m : ℝ) * (2 * Real.sqrt (2 * (m : ℝ))) by positivity)
    linarith
  linarith

private lemma G_anti_diff_le_u4 : G_anti z1 - G_anti z0 ≤ 1191 / 1000 := by
  have hphi0 := Phi_z0_bounds_u4
  have hphi1 := Phi_z1_le_u4
  have hphi0_pos : 0 < Phi z0 := by linarith
  have hphi1_pos : 0 < Phi z1 := Phi_pos_u4 (by dsimp [z1]; linarith [sqrt_two_bounds_u4.1])
  have hlog_le : Real.log (Phi z1) - Real.log (Phi z0) ≤ 705 / 1000 := by
    rw [← Real.log_div (ne_of_gt hphi1_pos) (ne_of_gt hphi0_pos)]
    rw [Real.log_le_iff_le_exp (div_pos hphi1_pos hphi0_pos)]
    have hdiv : Phi z1 / Phi z0 ≤ 20232 / 10000 := by
      rw [div_le_iff₀ hphi0_pos]; linarith
    have hexp : (20232 / 10000 : ℝ) ≤ Real.exp (705 / 1000) := by
      have h1 : Real.exp (705 / 1000) = (Real.exp (235 / 1000)) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      have h2 := exp_ge_cubic_u4 (u := (235 / 1000 : ℝ)) (by norm_num)
      have h3 : (20232 / 10000 : ℝ) ≤ (1 + 235 / 1000 + (235 / 1000) ^ 2 / 2 + (235 / 1000) ^ 3 / 6) ^ 3 := by
        norm_num
      exact le_trans h3 (pow_le_pow_left₀ (by norm_num) h2 3)
    exact le_trans hdiv hexp
  have hc_pos : 0 < cCoeff := by
    dsimp [cCoeff]; linarith [millsR_z0_bounds_u4.1]
  have hc_le : cCoeff ≤ 21414 / 10000 := by
    dsimp [cCoeff]; linarith [millsR_z0_bounds_u4.2]
  have hlog_pos : 0 ≤ Real.log (Phi z1) - Real.log (Phi z0) := by
    have h1 : Phi z0 ≤ Phi z1 := by
      have hz01 : z0 ≤ z1 := by
        dsimp [z0, z1]; linarith [sqrt_two_bounds_u4.1]
      have hmono : Monotone Phi :=
        monotone_of_deriv_nonneg (fun x => (hasDerivAt_Phi_u4 x).differentiableAt)
          (fun x => by rw [(hasDerivAt_Phi_u4 x).deriv]; exact le_of_lt (gpdf_pos_u4 x))
      exact hmono hz01
    linarith [Real.log_le_log hphi0_pos h1]
  have hterm1 : cCoeff * (Real.log (Phi z1) - Real.log (Phi z0)) ≤ 15097 / 10000 := by
    have := mul_le_mul hc_le hlog_le hlog_pos (by norm_num)
    linarith
  have hterm2 : ((millsR z1) ^ 2 - (millsR z0) ^ 2) / 2 ≤ -3247 / 10000 := by
    have h1 : 0 < millsR z1 := millsR_pos_u4 (by dsimp [z1]; linarith [sqrt_two_bounds_u4.1])
    have h2 := millsR_z1_le_u4
    have h3 := millsR_z0_bounds_u4.1
    nlinarith
  have hterm3 : (15 / 10000 : ℝ) * (z1 - z0) ≤ 51 / 10000 := by
    have hdiff : z1 - z0 = (24 / 10 : ℝ) * Real.sqrt 2 := by dsimp [z1, z0]; ring
    rw [hdiff]; linarith [sqrt_two_bounds_u4.2]
  unfold G_anti
  linarith

private lemma log_993_div_1000_ge_u4 : -(71 / 10000 : ℝ) ≤ Real.log (993 / 1000) := by
  rw [Real.le_log_iff_exp_le (by norm_num), Real.exp_neg, inv_eq_one_div,
      div_le_iff₀ (Real.exp_pos _)]
  have h1 := Real.add_one_le_exp (71 / 10000 : ℝ)
  linarith

private lemma log_3_div_10_le_u4 : Real.log (3 / 10) ≤ -(1201 / 1000 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num), Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  have h1 : Real.exp (1201 / 1000) = (Real.exp (1201 / 10000)) ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have h2 := exp_le_cubic_abs_u4 (x := (1201 / 10000 : ℝ)) (by norm_num)
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1201 / 10000)] at h2
  have h3 : (1 + 1201 / 10000 + (1201 / 10000) ^ 2 / 2 + (1201 / 10000) ^ 3 / 3 : ℝ) ^ 10 ≤
      (3 / 10 : ℝ)⁻¹ := by norm_num
  exact le_trans (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h2 10) h3

private lemma choose_middle_lower_u4 (m : ℕ) :
    (4 : ℝ) ^ m ≤ (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
  have hnat : 4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
    have h4 : 4 ^ m = 2 ^ (2 * m) := by
      rw [pow_mul]; norm_num
    rw [h4, ← Nat.sum_range_choose (2 * m)]
    calc ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j
        ≤ ∑ _j ∈ Finset.range (2 * m + 1), (2 * m).choose m :=
          Finset.sum_le_sum fun j _ => by
            simpa [Nat.mul_div_right m (by omega : 0 < 2)] using Nat.choose_le_middle j (2 * m)
      _ = (2 * m + 1) * (2 * m).choose m := by simp
  exact_mod_cast hnat

open Classical in
private lemma P_event_half_eq_card_u4 (m : ℕ) :
    let k := Nat.ceil ((m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m)
    P_event_u4 (2 * m) k (1 / 2) * (2 : ℝ) ^ ((2 * m).choose 2) =
      ((Finset.univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
        ∀ v : Fin (2 * m), (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m ≤ (G.degree v : ℝ)).card : ℝ) := by
  classical
  intro k
  have hbw : ∀ x : EdgeIdx_u4 (2 * m) → Bool,
      bernWeight_u4 (1 / 2 : ℝ) x = ((2 : ℝ) ^ ((2 * m).choose 2))⁻¹ := by
    intro x
    unfold bernWeight_u4
    have h1 : ∀ i : EdgeIdx_u4 (2 * m), (if x i then (1 / 2 : ℝ) else 1 - 1 / 2) = (2 : ℝ)⁻¹ := by
      intro i; cases x i <;> norm_num
    simp_rw [h1]
    rw [Finset.prod_const, Finset.card_univ, card_EdgeIdx_u4, inv_pow]
  unfold P_event_u4
  simp_rw [hbw]
  rw [Finset.sum_mul]
  have hterm : ∀ x : EdgeIdx_u4 (2 * m) → Bool,
      (if minDegEvent_u4 (2 * m) k x then ((2 : ℝ) ^ ((2 * m).choose 2))⁻¹ else 0) *
        (2 : ℝ) ^ ((2 * m).choose 2) =
      if minDegEvent_u4 (2 * m) k x then (1 : ℝ) else 0 := by
    intro x
    split_ifs
    · exact inv_mul_cancel₀ (by positivity)
    · simp
  simp_rw [hterm]
  simp only [Finset.sum_boole]
  congr 1
  symm
  refine Finset.card_bij (fun G _ => graphEquivBool (2 * m) G) ?_ ?_ ?_
  · intro G hG
    rw [Finset.mem_filter] at hG ⊢
    refine ⟨Finset.mem_univ _, fun v => ?_⟩
    rw [degBool_graphEquivBool_u4]
    exact Nat.ceil_le.mpr (hG.2 v)
  · intro G1 _ G2 _ h
    exact (graphEquivBool (2 * m)).injective h
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨(graphEquivBool (2 * m)).symm x, ?_, (graphEquivBool (2 * m)).apply_symm_apply x⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun v => ?_⟩
    have hdeg := degBool_graphEquivBool_u4 ((graphEquivBool (2 * m)).symm x) v
    rw [(graphEquivBool (2 * m)).apply_symm_apply x] at hdeg
    have hk : k ≤ ((graphEquivBool (2 * m)).symm x).degree v := by
      rw [← hdeg]; exact hx.2 v
    exact Nat.ceil_le.mp hk

theorem H2_proved_u4 :
    OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1_H2_R1.H2
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 24 : ℕ), binom_ratio_millsR_bound_u4] with m hm hbr
  set k := Nat.ceil ((m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m)
  set p1 := (1 / 2 : ℝ) + (24 / 20 : ℝ) / Real.sqrt m
  have hmR : (10 ^ 24 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsm : (10 ^ 12 : ℝ) ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hsm_pos : 0 < Real.sqrt m := by linarith
  have hsm_sq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
  have hp1_gt : (1 / 2 : ℝ) ≤ p1 := by
    dsimp [p1]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 24 / 20) (le_of_lt hsm_pos)]
  have hk_lt_n : k ≤ 2 * m - 1 := by
    have hk_le : (k : ℝ) ≤ (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m + 1 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m by positivity)
      linarith
    have : (k : ℝ) ≤ 2 * (m : ℝ) - 1 := by nlinarith [hsm_sq]
    have hn' : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
    rw [← hn'] at this; exact_mod_cast this
  -- Apply antitoneOn_of_deriv_nonpos to f(q) = log(P_event_u4 (2m) k q) - m * G_anti (z_of_p m q)
  let f : ℝ → ℝ := fun q => Real.log (P_event_u4 (2 * m) k q) - (m : ℝ) * G_anti (z_of_p m q)
  have hf_hasDeriv : ∀ q ∈ Set.Icc (1 / 2 : ℝ) p1, DifferentiableAt ℝ f q := by
    intro q hq
    have hq0 : 0 < q := by linarith [hq.1]
    have hq1 : q < 1 := by
      have : (24 / 20 : ℝ) / Real.sqrt m < 1 / 2 := by rw [div_lt_iff₀ hsm_pos]; linarith
      have hq2 : q ≤ 1 / 2 + (24 / 20 : ℝ) / Real.sqrt m := hq.2
      linarith
    have hP_pos := P_event_pos_u4 (n := 2 * m) (k := k) hk_lt_n hq0 hq1
    have hd1 := hasDerivAt_log_P_event_u4 (m := m) (k := k) hq0 hq1 hP_pos ⟨0, by omega⟩
    have hz_lo : (-1 / 50 : ℝ) ≤ z_of_p m q := by
      have : z0 ≤ z_of_p m q := by
        dsimp [z_of_p, z0]
        have : 0 ≤ 2 * Real.sqrt (2 * (m : ℝ)) * (q - 1 / 2) :=
          mul_nonneg (by positivity) (by linarith [hq.1])
        linarith
      exact le_trans z0_ge_u4 this
    have hd2 := ((hasDerivAt_G_anti_u4 hz_lo).comp q (hasDerivAt_z_of_p_u4 m q)).const_mul (m : ℝ)
    exact (hd1.sub hd2).differentiableAt
  have hanti : AntitoneOn f (Set.Icc (1 / 2 : ℝ) p1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun q hq => (hf_hasDeriv q hq).continuousAt.continuousWithinAt)
      (fun q hq => (hf_hasDeriv q (interior_subset hq)).differentiableWithinAt)
      (fun q hq => ?_)
    have hq' := interior_subset hq
    exact deriv_log_P_event_le_G_anti_u4 hm hbr hq'.1 hq'.2
  have hfg : f p1 ≤ f (1 / 2) :=
    hanti (Set.left_mem_Icc.mpr hp1_gt) (Set.right_mem_Icc.mpr hp1_gt) hp1_gt
  dsimp [f] at hfg
  rw [z_of_p_half_u4, z_of_p_p1_u4 (by omega)] at hfg
  have hP1_ge : (993 / 1000 : ℝ) ^ m ≤ P_event_u4 (2 * m) k p1 := P_event_p1_ge_u4 hm
  have hlogP1 : (m : ℝ) * Real.log (993 / 1000) ≤ Real.log (P_event_u4 (2 * m) k p1) := by
    have h := Real.log_le_log (by positivity) hP1_ge
    rwa [Real.log_pow] at h
  have hlogP0 : (m : ℝ) * (-(11981 / 10000 : ℝ)) ≤ Real.log (P_event_u4 (2 * m) k (1 / 2)) := by
    have h1 := log_993_div_1000_ge_u4
    have h2 := G_anti_diff_le_u4
    nlinarith
  have hP0_ge : (2 * (m : ℝ) + 1) * (3 / 10 : ℝ) ^ m ≤ P_event_u4 (2 * m) k (1 / 2) := by
    have hP0_pos : 0 < P_event_u4 (2 * m) k (1 / 2) :=
      P_event_pos_u4 (n := 2 * m) (k := k) hk_lt_n (by norm_num) (by norm_num)
    rw [← Real.log_le_log_iff (by positivity) hP0_pos,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlog_2m1 : Real.log (2 * (m : ℝ) + 1) ≤ (29 / 10000 : ℝ) * (m : ℝ) := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have h1 := exp_ge_cubic_u4 (u := (29 / 10000 : ℝ) * (m : ℝ)) (by positivity)
      nlinarith
    have h310 := log_3_div_10_le_u4
    nlinarith
  -- Bridge to H2
  have hcard := P_event_half_eq_card_u4 m
  dsimp only at hcard
  have hcm := choose_middle_lower_u4 m
  have hmul : ((6 : ℝ) / 5) ^ m * (2 : ℝ) ^ ((2 * m).choose 2) =
      (4 : ℝ) ^ m * ((3 / 10 : ℝ) ^ m * (2 : ℝ) ^ ((2 * m).choose 2)) := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [hmul, ← hcard]
  have h1 : (4 : ℝ) ^ m * ((3 / 10 : ℝ) ^ m * (2 : ℝ) ^ ((2 * m).choose 2)) ≤
      ((2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) *
        ((3 / 10 : ℝ) ^ m * (2 : ℝ) ^ ((2 * m).choose 2)) :=
    mul_le_mul_of_nonneg_right hcm (by positivity)
  have h2 : ((2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) *
      ((3 / 10 : ℝ) ^ m * (2 : ℝ) ^ ((2 * m).choose 2)) =
      ((2 * m).choose m : ℝ) * (((2 * (m : ℝ) + 1) * (3 / 10 : ℝ) ^ m) * (2 : ℝ) ^ ((2 * m).choose 2)) := by
    ring
  have h3 : ((2 * m).choose m : ℝ) * (((2 * (m : ℝ) + 1) * (3 / 10 : ℝ) ^ m) * (2 : ℝ) ^ ((2 * m).choose 2)) ≤
      ((2 * m).choose m : ℝ) * (P_event_u4 (2 * m) k (1 / 2) * (2 : ℝ) ^ ((2 * m).choose 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP0_ge (by positivity)) (Nat.cast_nonneg _)
  exact le_trans h1 (by linarith)

end Green91H2Proof

private theorem h_3 :
    OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1_H2_R1.H2 :=
  Green91H2Proof.H2_proved_u4

theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1.H2 := OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1_H2_R1.main h_1 h_3
