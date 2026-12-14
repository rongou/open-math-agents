import OMAStatements.S_arxiv_1804_02776
import Mathlib

-- Reduction arxiv-1804.02776.R1 of Kozma-Puder Spectral Gap Conjecture 1.11
-- (from Parzanchevski-Puder, Aldous's Spectral Gap Conjecture for Normal Sets,
-- Trans. Amer. Math. Soc. 373 (2020), arXiv:1804.02776)
-- Credit: @minimumnz
--
-- Mathematical overview:
-- Kozma and Puder (Conjecture 1.11 of arXiv:1804.02776) conjecture that there exist
-- k >= 4, 0 < c < 1, and N >= k + 2 such that for all n >= N and every symmetric
-- non-negative weight w : S_n -> R,
--   c * min (tupleGap k w false) (tupleGap k w true) <= regularGap w.
--
-- In this reduction we prove unconditionally:
-- 1. Multiplicative character identities for permutationSign on S_n, including
--    sign of transpositions and involution invariance.
-- 2. Structural properties of the variational spectral gap functional:
--    - Nonnegativity (0 <= regularGap w, 0 <= tupleGap k w signed) and BddBelow;
--    - Explicit admissible unit vectors on S_n (n >= 3, orthogonal to both 1 and
--      permutationSign via a 3-cycle) and OrderedTuple k n (1 <= k <= n, n >= 2);
--    - Exact vanishing for w = 0, exact invariance under erasing the identity
--      weight (w 1 := 0), and positive scaling homogeneity, reducing arbitrary
--      weights unconditionally to lazy-free symmetric probability distributions
--      (w 1 = 0, sum_sigma w sigma = 1) with strictly positive tuple gaps.
-- 3. Transitivity of S_n on OrderedTuple m n and uniform fiber cardinalities,
--    yielding two fundamental representation-theoretic comparison theorems:
--    - Tuple-dimension monotonicity: tupleGap k w signed <= tupleGap 1 w signed
--      for all 1 <= k <= n (n >= 2);
--    - The Schreier-Cayley spectral upper bound:
--        regularGap w <= min (tupleGap k w false) (tupleGap k w true)
--      for all 1 <= k and k + 2 <= n, proved by pulling back both untwisted and
--      sign-twisted k-tuple functions to S_n and using an odd transposition in
--      Stab(v_0) (enabled by k + 2 <= n) to annihilate the sign/trivial modes.
-- 4. Clean split into:
--    - H1: Parzanchevski-Puder Theorem 1.10 of arXiv:1804.02776 for normal
--      (conjugacy-invariant) lazy-free probability weights at k = 1 and c_1 = 1/2,
--      upgraded unconditionally to arbitrary k >= 4 via our tuple-dimension
--      monotonicity theorem;
--    - H2: The open non-normal lazy-free probability-measure core, equipped with
--      strict positivity 0 < min tupleGap and the proved upper bound
--      regularGap w <= min tupleGap.

namespace OMA.R_arxiv_1804_02776_R1

open scoped BigOperators
open Classical

def H1 : Prop :=
  ∃ (N₁ : ℕ), 6 ≤ N₁ ∧
    ∀ n : ℕ, N₁ ≤ n →
      ∀ w : OMA.S_arxiv_1804_02776.Permutation n → ℝ,
        (∀ σ, 0 ≤ w σ) → (∀ σ, w σ = w σ⁻¹) →
        w 1 = 0 → (∑ σ, w σ) = 1 →
        (∀ σ τ, w (τ * σ * τ⁻¹) = w σ) →
        (1 / 2 : ℝ) * OMA.S_arxiv_1804_02776.tupleGap 1 w false ≤
          OMA.S_arxiv_1804_02776.regularGap w

def H2 : Prop :=
  ∃ (k : ℕ) (c : ℝ) (N₂ : ℕ), 4 ≤ k ∧ 0 < c ∧ c < 1 ∧ k + 2 ≤ N₂ ∧
    ∀ n : ℕ, N₂ ≤ n →
      ∀ w : OMA.S_arxiv_1804_02776.Permutation n → ℝ,
        (∀ σ, 0 ≤ w σ) → (∀ σ, w σ = w σ⁻¹) →
        w 1 = 0 → (∑ σ, w σ) = 1 →
        ¬ (∀ σ τ, w (τ * σ * τ⁻¹) = w σ) →
        0 < min (OMA.S_arxiv_1804_02776.tupleGap k w false)
          (OMA.S_arxiv_1804_02776.tupleGap k w true) →
        OMA.S_arxiv_1804_02776.regularGap w ≤
          min (OMA.S_arxiv_1804_02776.tupleGap k w false)
            (OMA.S_arxiv_1804_02776.tupleGap k w true) →
        c * min (OMA.S_arxiv_1804_02776.tupleGap k w false)
          (OMA.S_arxiv_1804_02776.tupleGap k w true) ≤
            OMA.S_arxiv_1804_02776.regularGap w

-- Part 1: Character properties of permutationSign

lemma permutationSign_one {n : ℕ} :
    OMA.S_arxiv_1804_02776.permutationSign (1 : OMA.S_arxiv_1804_02776.Permutation n) = 1 := by
  simp [OMA.S_arxiv_1804_02776.permutationSign]

lemma permutationSign_sq {n : ℕ} (σ : OMA.S_arxiv_1804_02776.Permutation n) :
    (OMA.S_arxiv_1804_02776.permutationSign σ) ^ 2 = 1 := by
  unfold OMA.S_arxiv_1804_02776.permutationSign
  split_ifs <;> norm_num

lemma permutationSign_mul {n : ℕ} (g h : OMA.S_arxiv_1804_02776.Permutation n) :
    OMA.S_arxiv_1804_02776.permutationSign (g * h) =
      OMA.S_arxiv_1804_02776.permutationSign g * OMA.S_arxiv_1804_02776.permutationSign h := by
  unfold OMA.S_arxiv_1804_02776.permutationSign
  rw [map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign h) with hh | hh <;>
    simp [hg, hh]

lemma permutationSign_inv {n : ℕ} (σ : OMA.S_arxiv_1804_02776.Permutation n) :
    OMA.S_arxiv_1804_02776.permutationSign σ⁻¹ = OMA.S_arxiv_1804_02776.permutationSign σ := by
  have h1 : OMA.S_arxiv_1804_02776.permutationSign σ *
      OMA.S_arxiv_1804_02776.permutationSign σ⁻¹ = 1 := by
    rw [← permutationSign_mul, mul_inv_cancel, permutationSign_one]
  have h2 : OMA.S_arxiv_1804_02776.permutationSign σ *
      OMA.S_arxiv_1804_02776.permutationSign σ = 1 := by
    simpa [sq] using permutationSign_sq σ
  have hne : OMA.S_arxiv_1804_02776.permutationSign σ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    norm_num at h2
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma permutationSign_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    OMA.S_arxiv_1804_02776.permutationSign (Equiv.swap i j) = -1 := by
  unfold OMA.S_arxiv_1804_02776.permutationSign
  rw [Equiv.Perm.sign_swap hij]
  simp

-- Part 2: General properties of the variational gap functional

lemma gap_nonneg {n : ℕ} {V : Type} [Fintype V]
    (w : OMA.S_arxiv_1804_02776.Permutation n → ℝ)
    (act : OMA.S_arxiv_1804_02776.Permutation n → V → V)
    (twist : OMA.S_arxiv_1804_02776.Permutation n → ℝ)
    (admissible : (V → ℝ) → Prop)
    (hw : ∀ σ, 0 ≤ w σ) :
    0 ≤ OMA.S_arxiv_1804_02776.gap w act twist admissible := by
  apply Real.sInf_nonneg
  rintro r ⟨f, _, _, rfl⟩
  apply div_nonneg
  · exact Finset.sum_nonneg (fun σ _ =>
      mul_nonneg (hw σ) (Finset.sum_nonneg (fun v _ => sq_nonneg _)))
  · norm_num

lemma gap_bddBelow {n : ℕ} {V : Type} [Fintype V]
    (w : OMA.S_arxiv_1804_02776.Permutation n → ℝ)
    (act : OMA.S_arxiv_1804_02776.Permutation n → V → V)
    (twist : OMA.S_arxiv_1804_02776.Permutation n → ℝ)
    (admissible : (V → ℝ) → Prop)
    (hw : ∀ σ, 0 ≤ w σ) :
    BddBelow {r : ℝ | ∃ f : V → ℝ, (∑ v, (f v) ^ 2) = 1 ∧ admissible f ∧
      r = (∑ σ, w σ * ∑ v, (f (act σ v) - twist σ * f v) ^ 2) / 2} := by
  refine ⟨0, ?_⟩
  rintro r ⟨f, _, _, rfl⟩
  apply div_nonneg
  · exact Finset.sum_nonneg (fun σ _ =>
      mul_nonneg (hw σ) (Finset.sum_nonneg (fun v _ => sq_nonneg _)))
  · norm_num

lemma gap_zero_of_forall_zero {n : ℕ} {V : Type} [Fintype V]
    (w : OMA.S_arxiv_1804_02776.Permutation n → ℝ)
    (act : OMA.S_arxiv_1804_02776.Permutation n → V → V)
    (twist : OMA.S_arxiv_1804_02776.Permutation n → ℝ)
    (admissible : (V → ℝ) → Prop)
    (hw0 : ∀ σ, w σ = 0) :
    OMA.S_arxiv_1804_02776.gap w act twist admissible = 0 := by
  have hnonneg : 0 ≤ OMA.S_arxiv_1804_02776.gap w act twist admissible :=
    gap_nonneg w act twist admissible (fun σ => (hw0 σ).symm ▸ le_rfl)
  have hle : OMA.S_arxiv_1804_02776.gap w act twist admissible ≤ 0 := by
    unfold OMA.S_arxiv_1804_02776.gap
    by_cases hne : ({r : ℝ | ∃ f : V → ℝ, (∑ v, (f v) ^ 2) = 1 ∧ admissible f ∧
        r = (∑ σ, w σ * ∑ v, (f (act σ v) - twist σ * f v) ^ 2) / 2}).Nonempty
    · obtain ⟨r, f, hf1, hfa, rfl⟩ := hne
      have hr0 : (∑ σ, w σ * ∑ v, (f (act σ v) - twist σ * f v) ^ 2) / 2 = 0 := by
        simp [hw0]
      have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ f : V → ℝ, (∑ v, (f v) ^ 2) = 1 ∧ admissible f ∧
          r = (∑ σ, w σ * ∑ v, (f (act σ v) - twist σ * f v) ^ 2) / 2} :=
        ⟨f, hf1, hfa, hr0.symm⟩
      exact csInf_le (gap_bddBelow w act twist admissible (fun σ => (hw0 σ).symm ▸ le_rfl)) hmem
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
  linarith

lemma gap_erase_one {n : ℕ} {V : Type} [Fintype V]
    (w : OMA.S_arxiv_1804_02776.Permutation n → ℝ)
    (act : OMA.S_arxiv_1804_02776.Permutation n → V → V)
    (twist : OMA.S_arxiv_1804_02776.Permutation n → ℝ)
    (admissible : (V → ℝ) → Prop)
    (hact1 : ∀ v, act 1 v = v) (htwist1 : twist 1 = 1) :
    OMA.S_arxiv_1804_02776.gap (fun σ => if σ = 1 then 0 else w σ) act twist admissible =
      OMA.S_arxiv_1804_02776.gap w act twist admissible := by
  unfold OMA.S_arxiv_1804_02776.gap
  congr 1
  ext r
  refine ⟨fun ⟨f, h1, ha, hr⟩ => ⟨f, h1, ha, hr.trans ?_⟩,
    fun ⟨f, h1, ha, hr⟩ => ⟨f, h1, ha, hr.trans ?_⟩⟩
  · congr 1
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    by_cases hσ : σ = 1
    · subst hσ
      simp [hact1, htwist1]
    · simp [hσ]
  · congr 1
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    by_cases hσ : σ = 1
    · subst hσ
      simp [hact1, htwist1]
    · simp [hσ]

lemma gap_smul_pos {n : ℕ} {V : Type} [Fintype V]
    (w : OMA.S_arxiv_1804_02776.Permutation n → ℝ)
    (act : OMA.S_arxiv_1804_02776.Permutation n → V → V)
    (twist : OMA.S_arxiv_1804_02776.Permutation n → ℝ)
    (admissible : (V → ℝ) → Prop)
    (hw : ∀ σ, 0 ≤ w σ)
    (hadm : ∃ f : V → ℝ, (∑ v, (f v) ^ 2) = 1 ∧ admissible f)
    {a : ℝ} (ha : 0 < a) :
    OMA.S_arxiv_1804_02776.gap (fun σ => a * w σ) act twist admissible =
      a * OMA.S_arxiv_1804_02776.gap w act twist admissible := by
  unfold OMA.S_arxiv_1804_02776.gap
  let Sw : Set ℝ := {r : ℝ | ∃ f : V → ℝ, (∑ v, (f v) ^ 2) = 1 ∧ admissible f ∧
    r = (∑ σ, w σ * ∑ v, (f (act σ v) - twist σ * f v) ^ 2) / 2}
  let Saw : Set ℝ := {r : ℝ | ∃ f : V → ℝ, (∑ v, (f v) ^ 2) = 1 ∧ admissible f ∧
    r = (∑ σ, (a * w σ) * ∑ v, (f (act σ v) - twist σ * f v) ^ 2) / 2}
  change sInf Saw = a * sInf Sw
  obtain ⟨f₀, hf₀_norm, hf₀_adm⟩ := hadm
  have hSw_ne : Sw.Nonempty := ⟨_, f₀, hf₀_norm, hf₀_adm, rfl⟩
  have hSaw_ne : Saw.Nonempty := ⟨_, f₀, hf₀_norm, hf₀_adm, rfl⟩
  have hSw_bdd : BddBelow Sw := gap_bddBelow w act twist admissible hw
  have hSaw_bdd : BddBelow Saw :=
    gap_bddBelow (fun σ => a * w σ) act twist admissible (fun σ => mul_nonneg ha.le (hw σ))
  have hscale : ∀ f : V → ℝ,
      (∑ σ, (a * w σ) * ∑ v, (f (act σ v) - twist σ * f v) ^ 2) / 2 =
        a * ((∑ σ, w σ * ∑ v, (f (act σ v) - twist σ * f v) ^ 2) / 2) := by
    intro f
    have hs : (∑ σ, (a * w σ) * ∑ v, (f (act σ v) - twist σ * f v) ^ 2) =
        a * ∑ σ, w σ * ∑ v, (f (act σ v) - twist σ * f v) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun σ _ => mul_assoc _ _ _)
    rw [hs, mul_div_assoc]
  apply le_antisymm
  · have hdiv : a⁻¹ * sInf Saw ≤ sInf Sw := by
      refine le_csInf hSw_ne ?_
      rintro r ⟨f, hf1, hfa, rfl⟩
      have hmem : a * ((∑ σ, w σ * ∑ v, (f (act σ v) - twist σ * f v) ^ 2) / 2) ∈ Saw :=
        ⟨f, hf1, hfa, (hscale f).symm⟩
      have hle := csInf_le hSaw_bdd hmem
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ha.le)
      rwa [inv_mul_cancel_left₀ ha.ne'] at hmul
    have hmul := mul_le_mul_of_nonneg_left hdiv ha.le
    rwa [mul_inv_cancel_left₀ ha.ne'] at hmul
  · refine le_csInf hSaw_ne ?_
    rintro r' ⟨f, hf1, hfa, rfl⟩
    rw [hscale f]
    have hmem : (∑ σ, w σ * ∑ v, (f (act σ v) - twist σ * f v) ^ 2) / 2 ∈ Sw :=
      ⟨f, hf1, hfa, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hSw_bdd hmem) ha.le

-- Part 3: Explicit admissible unit vectors on S_n and OrderedTuple k n

lemma two_point_unit_zero_sum {V : Type} [Fintype V] [DecidableEq V] {x y : V} (hxy : x ≠ y) :
    let f : V → ℝ := fun v =>
      if v = x then 1 / Real.sqrt 2 else if v = y then -(1 / Real.sqrt 2) else 0
    (∑ v, (f v) ^ 2) = 1 ∧ (∑ v, f v) = 0 := by
  intro f
  have hsub1 : ∀ v ∉ ({x, y} : Finset V), (f v) ^ 2 = 0 := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [f, hv.1, hv.2]
  have hsub2 : ∀ v ∉ ({x, y} : Finset V), f v = 0 := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [f, hv.1, hv.2]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := by
    intro h0
    rw [h0] at hsq2
    norm_num at hsq2
  constructor
  · rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset V)) (fun v _ hv => hsub1 v hv)]
    rw [Finset.sum_pair hxy]
    simp only [f, ↓reduceIte, if_neg hxy.symm]
    field_simp [hne2]
    linarith [hsq2]
  · rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset V)) (fun v _ hv => hsub2 v hv)]
    rw [Finset.sum_pair hxy]
    simp [f, hxy.symm]

lemma exists_regular_admissible {n : ℕ} (hn3 : 3 ≤ n) :
    ∃ f : OMA.S_arxiv_1804_02776.Permutation n → ℝ,
      (∑ g, (f g) ^ 2) = 1 ∧
      ((∑ g, f g) = 0 ∧ (∑ g, OMA.S_arxiv_1804_02776.permutationSign g * f g) = 0) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h => by have hv := congr_arg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have h12 : i₁ ≠ i₂ := fun h => by have hv := congr_arg Fin.val h; dsimp [i₁, i₂] at hv; omega
  have h02 : i₀ ≠ i₂ := fun h => by have hv := congr_arg Fin.val h; dsimp [i₀, i₂] at hv; omega
  let g₀ : OMA.S_arxiv_1804_02776.Permutation n := Equiv.swap i₀ i₁ * Equiv.swap i₁ i₂
  have h1_ne_g₀ : (1 : OMA.S_arxiv_1804_02776.Permutation n) ≠ g₀ := by
    intro heq
    have happ := congr_fun (congr_arg DFunLike.coe heq) i₀
    have hsw2 : Equiv.swap i₁ i₂ i₀ = i₀ := Equiv.swap_apply_of_ne_of_ne h01 h02
    have hsw1 : Equiv.swap i₀ i₁ i₀ = i₁ := Equiv.swap_apply_left i₀ i₁
    simp only [g₀, Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul, Function.comp_apply,
      hsw2, hsw1] at happ
    exact h01 happ
  have hsgn_g₀ : OMA.S_arxiv_1804_02776.permutationSign g₀ = 1 := by
    dsimp [g₀]
    rw [permutationSign_mul, permutationSign_swap h01, permutationSign_swap h12]
    norm_num
  let f : OMA.S_arxiv_1804_02776.Permutation n → ℝ := fun g =>
    if g = 1 then 1 / Real.sqrt 2 else if g = g₀ then -(1 / Real.sqrt 2) else 0
  obtain ⟨hnorm, hsum0⟩ := two_point_unit_zero_sum h1_ne_g₀
  refine ⟨f, hnorm, hsum0, ?_⟩
  have hsub : ∀ g ∉ ({1, g₀} : Finset (OMA.S_arxiv_1804_02776.Permutation n)),
      OMA.S_arxiv_1804_02776.permutationSign g * f g = 0 := by
    intro g hg
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    simp [f, hg.1, hg.2]
  rw [← Finset.sum_subset (Finset.subset_univ ({1, g₀} : Finset _)) (fun g _ hg => hsub g hg)]
  rw [Finset.sum_pair h1_ne_g₀]
  simp [f, h1_ne_g₀.symm, permutationSign_one, hsgn_g₀]

lemma exists_tuple_admissible {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn2 : 2 ≤ n) :
    ∃ f : OMA.S_arxiv_1804_02776.OrderedTuple k n → ℝ,
      (∑ v, (f v) ^ 2) = 1 ∧ (∑ v, f v) = 0 := by
  let v₀ : OMA.S_arxiv_1804_02776.OrderedTuple k n :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩, fun i j h => Fin.ext (Fin.mk.inj h)⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hj01 : j₀ ≠ j₁ := fun h => by have hv := congr_arg Fin.val h; dsimp [j₀, j₁] at hv; omega
  let v₁ : OMA.S_arxiv_1804_02776.OrderedTuple k n :=
    OMA.S_arxiv_1804_02776.tupleAction (Equiv.swap j₀ j₁) v₀
  have hv_ne : v₀ ≠ v₁ := by
    intro heq
    let idx0 : Fin k := ⟨0, hk1⟩
    have happ := congr_fun (congr_arg DFunLike.coe heq) idx0
    have hv0_eq : v₀ idx0 = j₀ := rfl
    have hv1_eq : v₁ idx0 = j₁ := by
      change Equiv.swap j₀ j₁ (v₀ idx0) = j₁
      rw [hv0_eq, Equiv.swap_apply_left]
    rw [hv0_eq, hv1_eq] at happ
    exact hj01 happ
  obtain ⟨hnorm, hsum0⟩ := two_point_unit_zero_sum hv_ne
  exact ⟨_, hnorm, hsum0⟩

-- Part 4: Transitivity on ordered tuples, uniform fiber pullbacks, and spectral comparisons

lemma tupleAction_one {k n : ℕ} (v : OMA.S_arxiv_1804_02776.OrderedTuple k n) :
    OMA.S_arxiv_1804_02776.tupleAction 1 v = v := by
  ext i
  rfl

lemma tupleAction_mul {k n : ℕ} (α β : OMA.S_arxiv_1804_02776.Permutation n)
    (v : OMA.S_arxiv_1804_02776.OrderedTuple k n) :
    OMA.S_arxiv_1804_02776.tupleAction (α * β) v =
      OMA.S_arxiv_1804_02776.tupleAction α (OMA.S_arxiv_1804_02776.tupleAction β v) := by
  ext i
  rfl

lemma exists_perm_tupleAction {m n : ℕ}
    (u v : OMA.S_arxiv_1804_02776.OrderedTuple m n) :
    ∃ σ : OMA.S_arxiv_1804_02776.Permutation n,
      OMA.S_arxiv_1804_02776.tupleAction σ u = v := by
  let eu : Fin m ≃ ↑(Set.range u) := Equiv.ofInjective u u.injective
  let ev : Fin m ≃ ↑(Set.range v) := Equiv.ofInjective v v.injective
  have hcu : Fintype.card ↑(Set.range u) + Fintype.card ↑((Set.range u)ᶜ) = n := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.Set.sumCompl (Set.range u)), Fintype.card_fin]
  have hcv : Fintype.card ↑(Set.range v) + Fintype.card ↑((Set.range v)ᶜ) = n := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.Set.sumCompl (Set.range v)), Fintype.card_fin]
  have hru : Fintype.card ↑(Set.range u) = m := by
    rw [← Fintype.card_congr eu, Fintype.card_fin]
  have hrv : Fintype.card ↑(Set.range v) = m := by
    rw [← Fintype.card_congr ev, Fintype.card_fin]
  let ec : ↑((Set.range u)ᶜ) ≃ ↑((Set.range v)ᶜ) := Fintype.equivOfCardEq (by omega)
  let σ : OMA.S_arxiv_1804_02776.Permutation n :=
    (Equiv.Set.sumCompl (Set.range u)).symm.trans
      ((Equiv.sumCongr (eu.symm.trans ev) ec).trans (Equiv.Set.sumCompl (Set.range v)))
  refine ⟨σ, ?_⟩
  ext i
  change (σ (u i)).val = (v i).val
  have hmem : u i ∈ Set.range u := ⟨i, rfl⟩
  have h1 : (Equiv.Set.sumCompl (Set.range u)).symm (u i) = Sum.inl ⟨u i, hmem⟩ :=
    Equiv.Set.sumCompl_symm_apply_of_mem hmem
  have h2 : eu.symm ⟨u i, hmem⟩ = i :=
    eu.symm_apply_eq.mpr (Subtype.ext (congr_arg Subtype.val (Equiv.ofInjective_apply (⇑u) u.injective i)).symm)
  have hσ_eq : σ (u i) = v i := by
    dsimp [σ]
    rw [h1]
    simp [h2, ev, Equiv.ofInjective_apply]
  rw [hσ_eq]

lemma sum_comp_of_uniform_fibers {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (π : A → B) (M : ℕ)
    (hfib : ∀ b : B, (Finset.univ.filter (fun a : A => π a = b)).card = M)
    (Φ : B → ℝ) :
    (∑ a : A, Φ (π a)) = (M : ℝ) * ∑ b : B, Φ b := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ (π a)) (fun a => Φ (π a))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2]),
    Finset.sum_const, hfib b, nsmul_eq_mul]

lemma tupleGap_le_tupleGap_one {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn2 : 2 ≤ n)
    (w : OMA.S_arxiv_1804_02776.Permutation n → ℝ) (hw : ∀ σ, 0 ≤ w σ) (signed : Bool) :
    OMA.S_arxiv_1804_02776.tupleGap k w signed ≤
      OMA.S_arxiv_1804_02776.tupleGap 1 w signed := by
  let ρ : OMA.S_arxiv_1804_02776.OrderedTuple k n → OMA.S_arxiv_1804_02776.OrderedTuple 1 n :=
    fun v => ⟨fun _ => v ⟨0, hk1⟩, fun i j _ => Subsingleton.elim i j⟩
  have hρ_eq : ∀ (σ : OMA.S_arxiv_1804_02776.Permutation n)
      (v : OMA.S_arxiv_1804_02776.OrderedTuple k n),
      ρ (OMA.S_arxiv_1804_02776.tupleAction σ v) =
        OMA.S_arxiv_1804_02776.tupleAction σ (ρ v) := by
    intro σ v
    ext i
    rfl
  let v₀ : OMA.S_arxiv_1804_02776.OrderedTuple k n :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩, fun i j h => Fin.ext (Fin.mk.inj h)⟩
  let u₀ : OMA.S_arxiv_1804_02776.OrderedTuple 1 n := ρ v₀
  let M : ℕ := (Finset.univ.filter (fun v => ρ v = u₀)).card
  have hM_pos : 1 ≤ M := Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, rfl⟩⟩
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hsqrt_sq : (Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) := Real.sq_sqrt hM_real_pos.le
  have hfib : ∀ u : OMA.S_arxiv_1804_02776.OrderedTuple 1 n,
      (Finset.univ.filter (fun v => ρ v = u)).card = M := by
    intro u
    obtain ⟨σ, hσ⟩ := exists_perm_tupleAction u₀ u
    symm
    refine Finset.card_bij (fun v _ => OMA.S_arxiv_1804_02776.tupleAction σ v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hρ_eq, hv.2, hσ]
    · intro v₁ _ v₂ _ heq
      have hinv := congr_arg (OMA.S_arxiv_1804_02776.tupleAction σ⁻¹) heq
      simpa [← tupleAction_mul, tupleAction_one] using hinv
    · intro v' hv'
      rw [Finset.mem_filter] at hv'
      refine ⟨OMA.S_arxiv_1804_02776.tupleAction σ⁻¹ v', ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hρ_eq, hv'.2, ← hσ, ← tupleAction_mul, inv_mul_cancel, tupleAction_one]
      · simp [← tupleAction_mul, tupleAction_one]
  obtain ⟨f₀, hf₀1, hf₀0⟩ := exists_tuple_admissible (le_refl 1) (by omega) hn2
  unfold OMA.S_arxiv_1804_02776.tupleGap OMA.S_arxiv_1804_02776.gap
  let twist : OMA.S_arxiv_1804_02776.Permutation n → ℝ :=
    fun σ => if signed then OMA.S_arxiv_1804_02776.permutationSign σ else 1
  have hS1_ne : ({r : ℝ | ∃ f : OMA.S_arxiv_1804_02776.OrderedTuple 1 n → ℝ,
      (∑ u, (f u) ^ 2) = 1 ∧ (∑ u, f u) = 0 ∧
      r = (∑ σ, w σ * ∑ u, (f (OMA.S_arxiv_1804_02776.tupleAction σ u) -
        twist σ * f u) ^ 2) / 2}).Nonempty := ⟨_, f₀, hf₀1, hf₀0, rfl⟩
  have hSk_bdd := gap_bddBelow w (OMA.S_arxiv_1804_02776.tupleAction (k := k)) twist
    (fun F => (∑ v, F v) = 0) hw
  refine le_csInf hS1_ne ?_
  rintro r ⟨f, hf_norm, hf_zero, rfl⟩
  let F : OMA.S_arxiv_1804_02776.OrderedTuple k n → ℝ := fun v => f (ρ v) / Real.sqrt (M : ℝ)
  have hF_norm : (∑ v, (F v) ^ 2) = 1 := by
    have h1 : (∑ v, (F v) ^ 2) = (M : ℝ) * ∑ u, (f u / Real.sqrt (M : ℝ)) ^ 2 :=
      sum_comp_of_uniform_fibers ρ M hfib (fun u => (f u / Real.sqrt (M : ℝ)) ^ 2)
    rw [h1]
    have h2 : (∑ u, (f u / Real.sqrt (M : ℝ)) ^ 2) = (∑ u, (f u) ^ 2) / (M : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [div_pow, hsqrt_sq]
    rw [h2, hf_norm, mul_div_cancel₀ _ hM_real_pos.ne']
  have hF_zero : (∑ v, F v) = 0 := by
    have h1 : (∑ v, F v) = (M : ℝ) * ∑ u, (f u / Real.sqrt (M : ℝ)) :=
      sum_comp_of_uniform_fibers ρ M hfib (fun u => f u / Real.sqrt (M : ℝ))
    rw [h1, ← Finset.sum_div, hf_zero, zero_div, mul_zero]
  have hF_energy :
      (∑ σ, w σ * ∑ v, (F (OMA.S_arxiv_1804_02776.tupleAction σ v) - twist σ * F v) ^ 2) / 2 =
        (∑ σ, w σ * ∑ u, (f (OMA.S_arxiv_1804_02776.tupleAction σ u) - twist σ * f u) ^ 2) / 2 := by
    congr 1
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    congr 1
    have hinner : ∀ v,
        (F (OMA.S_arxiv_1804_02776.tupleAction σ v) - twist σ * F v) ^ 2 =
          (f (OMA.S_arxiv_1804_02776.tupleAction σ (ρ v)) - twist σ * f (ρ v)) ^ 2 / (M : ℝ) := by
      intro v
      dsimp [F]
      rw [hρ_eq, ← mul_div_assoc, ← sub_div, div_pow, hsqrt_sq]
    simp_rw [hinner]
    rw [sum_comp_of_uniform_fibers ρ M hfib
      (fun u => (f (OMA.S_arxiv_1804_02776.tupleAction σ u) - twist σ * f u) ^ 2 / (M : ℝ))]
    rw [← Finset.sum_div, mul_div_cancel₀ _ hM_real_pos.ne']
  exact csInf_le hSk_bdd ⟨F, hF_norm, hF_zero, hF_energy.symm⟩

lemma regularGap_le_tupleGap {k n : ℕ} (hk1 : 1 ≤ k) (hkn2 : k + 2 ≤ n)
    (w : OMA.S_arxiv_1804_02776.Permutation n → ℝ)
    (hw : ∀ σ, 0 ≤ w σ) (hsym : ∀ σ, w σ = w σ⁻¹) (signed : Bool) :
    OMA.S_arxiv_1804_02776.regularGap w ≤
      OMA.S_arxiv_1804_02776.tupleGap k w signed := by
  let v₀ : OMA.S_arxiv_1804_02776.OrderedTuple k n :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (Fin.mk.inj h)⟩
  let π : OMA.S_arxiv_1804_02776.Permutation n → OMA.S_arxiv_1804_02776.OrderedTuple k n :=
    fun g => OMA.S_arxiv_1804_02776.tupleAction g⁻¹ v₀
  have hπ_right : ∀ (g σ : OMA.S_arxiv_1804_02776.Permutation n),
      π (g * σ) = OMA.S_arxiv_1804_02776.tupleAction σ⁻¹ (π g) := by
    intro g σ
    dsimp [π]
    rw [mul_inv_rev, tupleAction_mul]
  let M : ℕ := (Finset.univ.filter (fun g => π g = v₀)).card
  have hπ1 : π 1 = v₀ := by
    dsimp [π]
    rw [inv_one, tupleAction_one]
  have hM_pos : 1 ≤ M := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hπ1⟩⟩
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hsqrt_sq : (Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) := Real.sq_sqrt hM_real_pos.le
  have hfib : ∀ v : OMA.S_arxiv_1804_02776.OrderedTuple k n,
      (Finset.univ.filter (fun g => π g = v)).card = M := by
    intro v
    obtain ⟨σ, hσ⟩ := exists_perm_tupleAction v₀ v
    symm
    refine Finset.card_bij (fun g _ => g * σ⁻¹) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hπ_right, inv_inv, hg.2, hσ]
    · intro g₁ _ g₂ _ heq
      exact mul_right_cancel heq
    · intro g' hg'
      rw [Finset.mem_filter] at hg'
      refine ⟨g' * σ, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hπ_right, hg'.2, ← hσ, ← tupleAction_mul, inv_mul_cancel, tupleAction_one]
  -- Odd transposition in Stab(v₀) enabled by k + 2 ≤ n
  let a₀ : Fin n := ⟨k, by omega⟩
  let b₀ : Fin n := ⟨k + 1, by omega⟩
  have hab₀ : a₀ ≠ b₀ := fun h => by have hv := congr_arg Fin.val h; dsimp [a₀, b₀] at hv; omega
  let τ₀ : OMA.S_arxiv_1804_02776.Permutation n := Equiv.swap a₀ b₀
  have hτ₀_sgn : OMA.S_arxiv_1804_02776.permutationSign τ₀ = -1 := permutationSign_swap hab₀
  have hτ₀_inv : τ₀⁻¹ = τ₀ := Equiv.swap_inv a₀ b₀
  have hτ₀_fix : OMA.S_arxiv_1804_02776.tupleAction τ₀ v₀ = v₀ := by
    ext i
    change (Equiv.swap a₀ b₀ (v₀ i)).val = (v₀ i).val
    have hvi : (v₀ i).val = i.val := rfl
    have hi_lt : i.val < k := i.isLt
    have ha_val : a₀.val = k := rfl
    have hb_val : b₀.val = k + 1 := rfl
    have hne_a : v₀ i ≠ a₀ := fun h => by
      have hv := congr_arg Fin.val h; omega
    have hne_b : v₀ i ≠ b₀ := fun h => by
      have hv := congr_arg Fin.val h; omega
    rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
  have hπ_left_τ₀ : ∀ g : OMA.S_arxiv_1804_02776.Permutation n, π (τ₀ * g) = π g := by
    intro g
    dsimp [π]
    rw [mul_inv_rev, hτ₀_inv, tupleAction_mul, hτ₀_fix]
  have hsgn_cancel : ∀ Φ : OMA.S_arxiv_1804_02776.OrderedTuple k n → ℝ,
      (∑ g, OMA.S_arxiv_1804_02776.permutationSign g * Φ (π g)) = 0 := by
    intro Φ
    have heq : (∑ g, OMA.S_arxiv_1804_02776.permutationSign g * Φ (π g)) =
        -(∑ g, OMA.S_arxiv_1804_02776.permutationSign g * Φ (π g)) := by
      conv_lhs =>
        rw [← Equiv.sum_comp (Equiv.mulLeft τ₀)
          (fun g => OMA.S_arxiv_1804_02776.permutationSign g * Φ (π g))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      change OMA.S_arxiv_1804_02776.permutationSign (τ₀ * g) * Φ (π (τ₀ * g)) =
        -(OMA.S_arxiv_1804_02776.permutationSign g * Φ (π g))
      rw [permutationSign_mul, hτ₀_sgn, hπ_left_τ₀]
      ring
    linarith
  obtain ⟨f₀, hf₀1, hf₀0⟩ := exists_tuple_admissible (k := k) (n := n) hk1 (by omega) (by omega)
  unfold OMA.S_arxiv_1804_02776.regularGap OMA.S_arxiv_1804_02776.tupleGap
    OMA.S_arxiv_1804_02776.gap
  let twist : OMA.S_arxiv_1804_02776.Permutation n → ℝ :=
    fun σ => if signed then OMA.S_arxiv_1804_02776.permutationSign σ else 1
  have htwist_sq : ∀ g, (twist g) ^ 2 = 1 := by
    intro g; dsimp [twist]; cases signed <;> simp [permutationSign_sq]
  have htwist_mul : ∀ g h, twist (g * h) = twist g * twist h := by
    intro g h; dsimp [twist]; cases signed <;> simp [permutationSign_mul]
  have htwist_inv : ∀ σ, twist σ⁻¹ = twist σ := by
    intro σ; dsimp [twist]; cases signed <;> simp [permutationSign_inv]
  have hSk_ne : ({r : ℝ | ∃ f : OMA.S_arxiv_1804_02776.OrderedTuple k n → ℝ,
      (∑ v, (f v) ^ 2) = 1 ∧ (∑ v, f v) = 0 ∧
      r = (∑ σ, w σ * ∑ v, (f (OMA.S_arxiv_1804_02776.tupleAction σ v) -
        twist σ * f v) ^ 2) / 2}).Nonempty := ⟨_, f₀, hf₀1, hf₀0, rfl⟩
  have hReg_bdd := gap_bddBelow w (fun σ g => g * σ) (fun _ => 1)
    (fun F => (∑ g, F g) = 0 ∧ (∑ g, OMA.S_arxiv_1804_02776.permutationSign g * F g) = 0) hw
  refine le_csInf hSk_ne ?_
  rintro r ⟨f, hf_norm, hf_zero, rfl⟩
  let F : OMA.S_arxiv_1804_02776.Permutation n → ℝ :=
    fun g => (twist g * f (π g)) / Real.sqrt (M : ℝ)
  have hF_norm : (∑ g, (F g) ^ 2) = 1 := by
    have hsq : ∀ g, (F g) ^ 2 = (f (π g)) ^ 2 / (M : ℝ) := by
      intro g
      dsimp [F]
      rw [div_pow, mul_pow, htwist_sq, one_mul, hsqrt_sq]
    simp_rw [hsq]
    rw [sum_comp_of_uniform_fibers π M hfib (fun v => (f v) ^ 2 / (M : ℝ)),
      ← Finset.sum_div, hf_norm, mul_div_cancel₀ _ hM_real_pos.ne']
  have hF_adm : (∑ g, F g) = 0 ∧
      (∑ g, OMA.S_arxiv_1804_02776.permutationSign g * F g) = 0 := by
    cases signed
    · constructor
      · have h1 : (∑ g, F g) = ∑ g, (f (π g) / Real.sqrt (M : ℝ)) := by
          refine Finset.sum_congr rfl (fun g _ => ?_)
          simp [F, twist]
        rw [h1, sum_comp_of_uniform_fibers π M hfib (fun v => f v / Real.sqrt (M : ℝ)),
          ← Finset.sum_div, hf_zero, zero_div, mul_zero]
      · have h1 : (∑ g, OMA.S_arxiv_1804_02776.permutationSign g * F g) =
            ∑ g, OMA.S_arxiv_1804_02776.permutationSign g * (f (π g) / Real.sqrt (M : ℝ)) := by
          refine Finset.sum_congr rfl (fun g _ => ?_)
          dsimp [F, twist]
          ring
        rw [h1]
        exact hsgn_cancel (fun v => f v / Real.sqrt (M : ℝ))
    · constructor
      · have h1 : (∑ g, F g) =
            ∑ g, OMA.S_arxiv_1804_02776.permutationSign g * (f (π g) / Real.sqrt (M : ℝ)) := by
          refine Finset.sum_congr rfl (fun g _ => ?_)
          dsimp [F, twist]
          ring
        rw [h1]
        exact hsgn_cancel (fun v => f v / Real.sqrt (M : ℝ))
      · have h1 : (∑ g, OMA.S_arxiv_1804_02776.permutationSign g * F g) =
            ∑ g, (f (π g) / Real.sqrt (M : ℝ)) := by
          refine Finset.sum_congr rfl (fun g _ => ?_)
          dsimp [F, twist]
          have hs2 := permutationSign_sq g
          calc OMA.S_arxiv_1804_02776.permutationSign g *
              (OMA.S_arxiv_1804_02776.permutationSign g * f (π g) / Real.sqrt (M : ℝ))
            _ = (OMA.S_arxiv_1804_02776.permutationSign g) ^ 2 * f (π g) / Real.sqrt (M : ℝ) := by
              ring
            _ = f (π g) / Real.sqrt (M : ℝ) := by rw [hs2, one_mul]
        rw [h1, sum_comp_of_uniform_fibers π M hfib (fun v => f v / Real.sqrt (M : ℝ)),
          ← Finset.sum_div, hf_zero, zero_div, mul_zero]
  have hF_energy :
      (∑ σ, w σ * ∑ g, (F (g * σ) - 1 * F g) ^ 2) / 2 =
        (∑ σ, w σ * ∑ v, (f (OMA.S_arxiv_1804_02776.tupleAction σ v) - twist σ * f v) ^ 2) / 2 := by
    congr 1
    have hper_σ : ∀ σ : OMA.S_arxiv_1804_02776.Permutation n,
        (∑ g, (F (g * σ) - 1 * F g) ^ 2) =
          ∑ v, (f (OMA.S_arxiv_1804_02776.tupleAction σ⁻¹ v) - twist σ⁻¹ * f v) ^ 2 := by
      intro σ
      have hpt : ∀ g,
          (F (g * σ) - 1 * F g) ^ 2 =
            (f (OMA.S_arxiv_1804_02776.tupleAction σ⁻¹ (π g)) - twist σ⁻¹ * f (π g)) ^ 2 / (M : ℝ) := by
        intro g
        dsimp [F]
        rw [one_mul, htwist_mul, hπ_right, htwist_inv]
        have hsq_g : (twist g) ^ 2 = 1 := htwist_sq g
        have hsq_σ : (twist σ) ^ 2 = 1 := htwist_sq σ
        have halg : (twist g * twist σ * f (OMA.S_arxiv_1804_02776.tupleAction σ⁻¹ (π g)) -
            twist g * f (π g)) ^ 2 =
              (f (OMA.S_arxiv_1804_02776.tupleAction σ⁻¹ (π g)) - twist σ * f (π g)) ^ 2 := by
          calc (twist g * twist σ * f (OMA.S_arxiv_1804_02776.tupleAction σ⁻¹ (π g)) -
              twist g * f (π g)) ^ 2
            _ = (twist g * twist σ * f (OMA.S_arxiv_1804_02776.tupleAction σ⁻¹ (π g)) -
                twist g * (twist σ) ^ 2 * f (π g)) ^ 2 := by rw [hsq_σ, mul_one]
            _ = (twist g) ^ 2 * (twist σ) ^ 2 *
                (f (OMA.S_arxiv_1804_02776.tupleAction σ⁻¹ (π g)) - twist σ * f (π g)) ^ 2 := by ring
            _ = (f (OMA.S_arxiv_1804_02776.tupleAction σ⁻¹ (π g)) - twist σ * f (π g)) ^ 2 := by
              rw [hsq_g, hsq_σ, one_mul, one_mul]
        rw [← sub_div, div_pow, hsqrt_sq, halg]
      simp_rw [hpt]
      rw [sum_comp_of_uniform_fibers π M hfib
        (fun v => (f (OMA.S_arxiv_1804_02776.tupleAction σ⁻¹ v) - twist σ⁻¹ * f v) ^ 2 / (M : ℝ)),
        ← Finset.sum_div, mul_div_cancel₀ _ hM_real_pos.ne']
    simp_rw [hper_σ]
    conv_lhs =>
      rw [← Equiv.sum_comp (Equiv.inv (OMA.S_arxiv_1804_02776.Permutation n))
        (fun σ => w σ * ∑ v, (f (OMA.S_arxiv_1804_02776.tupleAction σ⁻¹ v) - twist σ⁻¹ * f v) ^ 2)]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    change w σ⁻¹ * ∑ v, (f (OMA.S_arxiv_1804_02776.tupleAction σ⁻¹⁻¹ v) - twist σ⁻¹⁻¹ * f v) ^ 2 =
      w σ * ∑ v, (f (OMA.S_arxiv_1804_02776.tupleAction σ v) - twist σ * f v) ^ 2
    rw [← hsym σ, inv_inv]
  exact csInf_le hReg_bdd ⟨F, hF_norm, hF_adm, hF_energy.symm⟩

lemma regularGap_le_min_tupleGap {k n : ℕ} (hk1 : 1 ≤ k) (hkn2 : k + 2 ≤ n)
    (w : OMA.S_arxiv_1804_02776.Permutation n → ℝ)
    (hw : ∀ σ, 0 ≤ w σ) (hsym : ∀ σ, w σ = w σ⁻¹) :
    OMA.S_arxiv_1804_02776.regularGap w ≤
      min (OMA.S_arxiv_1804_02776.tupleGap k w false)
        (OMA.S_arxiv_1804_02776.tupleGap k w true) :=
  le_min (regularGap_le_tupleGap hk1 hkn2 w hw hsym false)
    (regularGap_le_tupleGap hk1 hkn2 w hw hsym true)

-- Part 5: Assembling main from H1 (Parzanchevski-Puder Theorem 1.10) and H2 (non-normal core)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1804_02776.main := by
  rintro ⟨N₁, hN₁6, h1⟩ ⟨k, c₂, N₂, hk4, hc₂_pos, hc₂_lt1, hkN₂, h2⟩
  let c : ℝ := min (1 / 2 : ℝ) c₂
  let N : ℕ := max N₁ N₂
  have hc_pos : 0 < c := lt_min (by norm_num) hc₂_pos
  have hc_lt1 : c < 1 := lt_of_le_of_lt (min_le_right _ _) hc₂_lt1
  have hkN : k + 2 ≤ N := hkN₂.trans (le_max_right N₁ N₂)
  refine ⟨k, c, N, hk4, hc_pos, hc_lt1, hkN, ?_⟩
  intro n hn w hw hsym
  have hnN₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hnN₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  have hkn2 : k + 2 ≤ n := hkN.trans hn
  have hn6 : 6 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  -- Step 1: Erase the identity weight w 1 := 0 without changing any spectral gap
  let w₁ : OMA.S_arxiv_1804_02776.Permutation n → ℝ :=
    fun σ => if σ = 1 then 0 else w σ
  have hw₁_nonneg : ∀ σ, 0 ≤ w₁ σ := by
    intro σ
    dsimp [w₁]
    split_ifs
    · exact le_rfl
    · exact hw σ
  have hw₁_sym : ∀ σ, w₁ σ = w₁ σ⁻¹ := by
    intro σ
    dsimp [w₁]
    by_cases hσ : σ = 1
    · subst hσ; simp
    · have hσ_inv : σ⁻¹ ≠ 1 := inv_ne_one.mpr hσ
      simp [hσ, hσ_inv, hsym σ]
  have hw₁_one : w₁ 1 = 0 := by simp [w₁]
  have hreg_w₁ : OMA.S_arxiv_1804_02776.regularGap w₁ = OMA.S_arxiv_1804_02776.regularGap w :=
    gap_erase_one w (fun σ g => g * σ) (fun _ => 1) _ (fun g => mul_one g) rfl
  have htup_w₁ : ∀ (m : ℕ) (s : Bool),
      OMA.S_arxiv_1804_02776.tupleGap m w₁ s = OMA.S_arxiv_1804_02776.tupleGap m w s := by
    intro m s
    exact gap_erase_one w (OMA.S_arxiv_1804_02776.tupleAction (k := m))
      (fun σ => if s then OMA.S_arxiv_1804_02776.permutationSign σ else 1) _
      tupleAction_one (by cases s <;> simp [permutationSign_one])
  rw [← hreg_w₁, ← htup_w₁ k false, ← htup_w₁ k true]
  -- Step 2: Handle the zero-weight case sum w₁ = 0 unconditionally
  let S : ℝ := ∑ σ, w₁ σ
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun σ _ => hw₁_nonneg σ)
  by_cases hS0 : S = 0
  · have hw₁_zero : ∀ σ, w₁ σ = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => hw₁_nonneg σ)).mp hS0
      exact fun σ => hall σ (Finset.mem_univ σ)
    have hreg0 : OMA.S_arxiv_1804_02776.regularGap w₁ = 0 :=
      gap_zero_of_forall_zero w₁ _ _ _ hw₁_zero
    have htup0 : OMA.S_arxiv_1804_02776.tupleGap k w₁ false = 0 :=
      gap_zero_of_forall_zero w₁ _ _ _ hw₁_zero
    have htup1 : OMA.S_arxiv_1804_02776.tupleGap k w₁ true = 0 :=
      gap_zero_of_forall_zero w₁ _ _ _ hw₁_zero
    rw [hreg0, htup0, htup1]
    simp
  -- Step 3: Normalize by S > 0 to a lazy-free symmetric probability distribution w₂
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    have hSinv_pos : 0 < S⁻¹ := inv_pos.mpr hS_pos
    let w₂ : OMA.S_arxiv_1804_02776.Permutation n → ℝ := fun σ => S⁻¹ * w₁ σ
    have hw₂_nonneg : ∀ σ, 0 ≤ w₂ σ := fun σ => mul_nonneg hSinv_pos.le (hw₁_nonneg σ)
    have hw₂_sym : ∀ σ, w₂ σ = w₂ σ⁻¹ := fun σ => by dsimp [w₂]; rw [hw₁_sym σ]
    have hw₂_one : w₂ 1 = 0 := by simp [w₂, hw₁_one]
    have hw₂_sum : (∑ σ, w₂ σ) = 1 := by
      dsimp [w₂]
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hS0
    have hw₁_eq_smul : w₁ = fun σ => S * w₂ σ := by
      ext σ
      dsimp [w₂]
      rw [mul_inv_cancel_left₀ hS0]
    have hreg_scale : OMA.S_arxiv_1804_02776.regularGap w₁ =
        S * OMA.S_arxiv_1804_02776.regularGap w₂ := by
      rw [hw₁_eq_smul]
      exact gap_smul_pos w₂ _ _ _ hw₂_nonneg (exists_regular_admissible (by omega)) hS_pos
    have htup_scale : ∀ s : Bool,
        OMA.S_arxiv_1804_02776.tupleGap k w₁ s =
          S * OMA.S_arxiv_1804_02776.tupleGap k w₂ s := by
      intro s
      rw [hw₁_eq_smul]
      exact gap_smul_pos w₂ _ _ _ hw₂_nonneg
        (exists_tuple_admissible hk1 (by omega) (by omega)) hS_pos
    rw [hreg_scale, htup_scale false, htup_scale true, ← mul_min_of_nonneg _ _ hS_pos.le]
    have hgoal_w₂ :
        c * min (OMA.S_arxiv_1804_02776.tupleGap k w₂ false)
          (OMA.S_arxiv_1804_02776.tupleGap k w₂ true) ≤
            OMA.S_arxiv_1804_02776.regularGap w₂ := by
      have hreg_nn : 0 ≤ OMA.S_arxiv_1804_02776.regularGap w₂ :=
        gap_nonneg w₂ _ _ _ hw₂_nonneg
      have htupF_nn : 0 ≤ OMA.S_arxiv_1804_02776.tupleGap k w₂ false :=
        gap_nonneg w₂ _ _ _ hw₂_nonneg
      have htupT_nn : 0 ≤ OMA.S_arxiv_1804_02776.tupleGap k w₂ true :=
        gap_nonneg w₂ _ _ _ hw₂_nonneg
      have hmin_nn : 0 ≤ min (OMA.S_arxiv_1804_02776.tupleGap k w₂ false)
          (OMA.S_arxiv_1804_02776.tupleGap k w₂ true) := le_min htupF_nn htupT_nn
      -- Step 4: Dichotomy between normal weights (H1 + tuple monotonicity) and non-normal (H2)
      by_cases hnorm : ∀ σ τ, w₂ (τ * σ * τ⁻¹) = w₂ σ
      · have h1_app := h1 n hnN₁ w₂ hw₂_nonneg hw₂_sym hw₂_one hw₂_sum hnorm
        have hmono : OMA.S_arxiv_1804_02776.tupleGap k w₂ false ≤
            OMA.S_arxiv_1804_02776.tupleGap 1 w₂ false :=
          tupleGap_le_tupleGap_one hk1 (by omega) (by omega) w₂ hw₂_nonneg false
        have hmin_le1 : min (OMA.S_arxiv_1804_02776.tupleGap k w₂ false)
            (OMA.S_arxiv_1804_02776.tupleGap k w₂ true) ≤
              OMA.S_arxiv_1804_02776.tupleGap 1 w₂ false :=
          (min_le_left _ _).trans hmono
        have hc_le_half : c ≤ 1 / 2 := min_le_left _ _
        calc c * min (OMA.S_arxiv_1804_02776.tupleGap k w₂ false)
              (OMA.S_arxiv_1804_02776.tupleGap k w₂ true)
          _ ≤ (1 / 2 : ℝ) * min (OMA.S_arxiv_1804_02776.tupleGap k w₂ false)
                (OMA.S_arxiv_1804_02776.tupleGap k w₂ true) :=
            mul_le_mul_of_nonneg_right hc_le_half hmin_nn
          _ ≤ (1 / 2 : ℝ) * OMA.S_arxiv_1804_02776.tupleGap 1 w₂ false :=
            mul_le_mul_of_nonneg_left hmin_le1 (by norm_num)
          _ ≤ OMA.S_arxiv_1804_02776.regularGap w₂ := h1_app
      · by_cases hmin_pos : 0 < min (OMA.S_arxiv_1804_02776.tupleGap k w₂ false)
            (OMA.S_arxiv_1804_02776.tupleGap k w₂ true)
        · have hupper := regularGap_le_min_tupleGap hk1 hkn2 w₂ hw₂_nonneg hw₂_sym
          have h2_app := h2 n hnN₂ w₂ hw₂_nonneg hw₂_sym hw₂_one hw₂_sum hnorm hmin_pos hupper
          have hc_le_c₂ : c ≤ c₂ := min_le_right _ _
          calc c * min (OMA.S_arxiv_1804_02776.tupleGap k w₂ false)
                (OMA.S_arxiv_1804_02776.tupleGap k w₂ true)
            _ ≤ c₂ * min (OMA.S_arxiv_1804_02776.tupleGap k w₂ false)
                  (OMA.S_arxiv_1804_02776.tupleGap k w₂ true) :=
              mul_le_mul_of_nonneg_right hc_le_c₂ hmin_nn
            _ ≤ OMA.S_arxiv_1804_02776.regularGap w₂ := h2_app
        · have hmin_zero : min (OMA.S_arxiv_1804_02776.tupleGap k w₂ false)
              (OMA.S_arxiv_1804_02776.tupleGap k w₂ true) = 0 :=
            le_antisymm (le_of_not_gt hmin_pos) hmin_nn
          rw [hmin_zero, mul_zero]
          exact hreg_nn
    calc c * (S * min (OMA.S_arxiv_1804_02776.tupleGap k w₂ false)
          (OMA.S_arxiv_1804_02776.tupleGap k w₂ true))
      _ = S * (c * min (OMA.S_arxiv_1804_02776.tupleGap k w₂ false)
            (OMA.S_arxiv_1804_02776.tupleGap k w₂ true)) := by ring
      _ ≤ S * OMA.S_arxiv_1804_02776.regularGap w₂ :=
        mul_le_mul_of_nonneg_left hgoal_w₂ hS_pos.le

end OMA.R_arxiv_1804_02776_R1
