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
