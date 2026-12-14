import OMAStatements.S_mo_341983

-- Reduction mo-341983.R1 of mo-341983
-- Credit: Sudharsan Rajendiran

/-!
Krenn-Engelhardt Equation System for Perfect-Matching Colourings:
Sharpness across All Excluded Regimes, Color-Embedding Monotonicity, and Collapsed Split

Credit: Sudharsan Rajendiran

This reduction establishes unconditional structural, symmetry, and sharpness theorems for the
Krenn-Engelhardt perfect-matching quantum-graph equation system in `OMA.S_mo_341983`, and uses
color-embedding monotonicity to collapse the entire two-parameter family `(m, c)` with `2 ≤ m`,
`3 ≤ c`, and `(m, c) ≠ (2, 3)` to two minimal boundary slices:

1. **Color-embedding monotonicity, symmetries, and non-degeneracy
   (`solvable_embed_colors`, `solvable_mono_colors`, `solvable_perm_colors`,
   `solvable_perm_vertices`, `exists_nonzero_monochromatic_edge`)**:
   pulling weights back along any color injection `Fin c₁ ↪ Fin c₂` preserves `Admissible` and
   `Solves`, so solvability at `(m, c₂)` implies solvability at `(m, c₁)` whenever `c₁ ≤ c₂`;
   moreover, any solution on `2m ≥ 2` vertices must assign at least one nonzero monochromatic
   non-loop edge incident to every vertex in every color.
2. **Master monochromatic involution construction (`exists_solves_of_involutions`) and complete
   sharpness of all three hypotheses (`2 ≤ m`, `3 ≤ c`, `(m, c) ≠ (2, 3)`)**:
   - `exists_solves_one`: `m = 1` is solvable for every `c : ℕ`.
   - `exists_solves_two_colors` and `exists_solves_le_two_colors`: `c ≤ 2` is solvable for every
     `m ≥ 1` via two monochromatic 1-factors forming the cycle `C_{2m}`.
   - `exists_solves_two_three`: `(m, c) = (2, 3)` is solvable via the Krenn-Gu-Zeilinger
     decomposition of `K_4` into three monochromatic 1-factors.
3. **2-way collapsed parameter split**:
   - `H1`: the single finite 4-vertex 4-color system `(m, c) = (2, 4)` (to which every `(2, c)`
     with `c ≥ 4` reduces by `solvable_mono_colors`).
   - `H2`: the 3-color slice `3 ≤ m` at `c = 3` (to which every `(m, c)` with `m ≥ 3` and `c ≥ 3`
     reduces by `solvable_mono_colors`).
-/

namespace OMA.R_mo_341983_R1

open OMA.S_mo_341983
open scoped Classical

private lemma fin2_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  rcases b with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rcases a with ⟨_ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma pairVertex_inj {m : ℕ} {j₁ j₂ : Fin m} {b₁ b₂ : Fin 2}
    (h : pairVertex m j₁ b₁ = pairVertex m j₂ b₂) : j₁ = j₂ ∧ b₁ = b₂ :=
  Prod.mk.inj (finProdFinEquiv.injective h)

private lemma pairVertex_zero_ne_one (m : ℕ) (j : Fin m) :
    pairVertex m j 0 ≠ pairVertex m j 1 := by
  intro h
  have hb := (pairVertex_inj h).2
  exact absurd hb (by decide)

private lemma exists_pairVertex_eq (m : ℕ) (v : Fin (m * 2)) :
    ∃ (j : Fin m) (b : Fin 2), pairVertex m j b = v :=
  ⟨(finProdFinEquiv.symm v).1, (finProdFinEquiv.symm v).2, finProdFinEquiv.apply_symm_apply v⟩

private lemma solvable_embed_colors {m c₁ c₂ : ℕ} (e : Fin c₁ ↪ Fin c₂)
    (h : ∃ ω : Fin (m * 2) → Fin (m * 2) → Fin c₂ → Fin c₂ → ℂ,
      Admissible m c₂ ω ∧ Solves m c₂ ω) :
    ∃ ω' : Fin (m * 2) → Fin (m * 2) → Fin c₁ → Fin c₁ → ℂ,
      Admissible m c₁ ω' ∧ Solves m c₁ ω' := by
  rcases h with ⟨ω, hAdm, hSol⟩
  refine ⟨fun v w a b => ω v w (e a) (e b), ⟨?_, ?_⟩, ?_⟩
  · intro v w a b
    exact hAdm.1 v w (e a) (e b)
  · intro v a b
    exact hAdm.2 v (e a) (e b)
  · intro x
    have hx := hSol (fun v => e (x v))
    have hconst_iff : (∀ i k : Fin (m * 2), e (x i) = e (x k)) ↔ ∀ i k : Fin (m * 2), x i = x k := by
      constructor
      · intro he i k
        exact e.injective (he i k)
      · intro hx' i k
        exact congrArg e (hx' i k)
    simpa only [hconst_iff] using hx

private lemma solvable_mono_colors {m c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    (h : ∃ ω : Fin (m * 2) → Fin (m * 2) → Fin c₂ → Fin c₂ → ℂ,
      Admissible m c₂ ω ∧ Solves m c₂ ω) :
    ∃ ω' : Fin (m * 2) → Fin (m * 2) → Fin c₁ → Fin c₁ → ℂ,
      Admissible m c₁ ω' ∧ Solves m c₁ ω' :=
  solvable_embed_colors (Fin.castLEEmb hc) h

private lemma solvable_perm_colors {m c : ℕ} (π : Equiv.Perm (Fin c))
    (h : ∃ ω : Fin (m * 2) → Fin (m * 2) → Fin c → Fin c → ℂ,
      Admissible m c ω ∧ Solves m c ω) :
    ∃ ω' : Fin (m * 2) → Fin (m * 2) → Fin c → Fin c → ℂ,
      Admissible m c ω' ∧ Solves m c ω' :=
  solvable_embed_colors π.toEmbedding h

private lemma solvable_perm_vertices {m c : ℕ} (τ : Equiv.Perm (Fin (m * 2)))
    (h : ∃ ω : Fin (m * 2) → Fin (m * 2) → Fin c → Fin c → ℂ,
      Admissible m c ω ∧ Solves m c ω) :
    ∃ ω' : Fin (m * 2) → Fin (m * 2) → Fin c → Fin c → ℂ,
      Admissible m c ω' ∧ Solves m c ω' := by
  rcases h with ⟨ω, hAdm, hSol⟩
  refine ⟨fun v w a b => ω (τ v) (τ w) a b, ⟨?_, ?_⟩, ?_⟩
  · intro v w a b
    exact hAdm.1 (τ v) (τ w) a b
  · intro v a b
    exact hAdm.2 (τ v) a b
  · intro x
    have hx := hSol (fun v => x (τ.symm v))
    have hsum :
        (∑ σ : Equiv.Perm (Fin (m * 2)), ∏ j : Fin m,
            ω (τ (σ (pairVertex m j 0))) (τ (σ (pairVertex m j 1)))
              (x (σ (pairVertex m j 0))) (x (σ (pairVertex m j 1)))) =
        (∑ σ : Equiv.Perm (Fin (m * 2)), ∏ j : Fin m,
            ω (σ (pairVertex m j 0)) (σ (pairVertex m j 1))
              (x (τ.symm (σ (pairVertex m j 0)))) (x (τ.symm (σ (pairVertex m j 1))))) := by
      let mulTauInv : Equiv.Perm (Fin (m * 2)) ≃ Equiv.Perm (Fin (m * 2)) := {
        toFun := fun σ => τ.symm * σ
        invFun := fun σ => τ * σ
        left_inv := fun σ => Equiv.ext fun v => τ.apply_symm_apply (σ v)
        right_inv := fun σ => Equiv.ext fun v => τ.symm_apply_apply (σ v)
      }
      have happ : ∀ σ : Equiv.Perm (Fin (m * 2)), mulTauInv σ = τ.symm * σ := fun _ => rfl
      rw [← Equiv.sum_comp mulTauInv]
      refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun j _ => ?_
      rw [happ σ]
      simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
    have hconst_iff :
        (∀ i k : Fin (m * 2), x (τ.symm i) = x (τ.symm k)) ↔ ∀ i k : Fin (m * 2), x i = x k := by
      constructor
      · intro h' i k
        simpa only [Equiv.symm_apply_apply] using h' (τ i) (τ k)
      · intro h' i k
        exact h' (τ.symm i) (τ.symm k)
    rw [hsum, hx]
    simp only [hconst_iff]

private lemma exists_nonzero_monochromatic_edge {m c : ℕ}
    {ω : Fin (m * 2) → Fin (m * 2) → Fin c → Fin c → ℂ}
    (hAdm : Admissible m c ω) (hSol : Solves m c ω)
    (v : Fin (m * 2)) (a : Fin c) :
    ∃ w : Fin (m * 2), w ≠ v ∧ ω v w a a ≠ 0 := by
  by_contra hnone
  have hall_zero : ∀ w : Fin (m * 2), ω v w a a = 0 := by
    intro w
    by_cases hw : w = v
    · rw [hw]
      exact hAdm.2 v a a
    · by_contra hnz
      exact hnone ⟨w, hw, hnz⟩
  have heq := hSol (fun _ => a)
  simp only [ implies_true, ↓reduceIte] at heq
  have hsum_zero :
      (∑ σ : Equiv.Perm (Fin (m * 2)), ∏ j : Fin m,
          ω (σ (pairVertex m j 0)) (σ (pairVertex m j 1)) a a) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => ?_
    obtain ⟨j, b, hjb⟩ := exists_pairVertex_eq m (σ.symm v)
    have hσjb : σ (pairVertex m j b) = v := by
      rw [hjb, Equiv.apply_symm_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rcases fin2_eq_zero_or_one b with rfl | rfl
    · rw [hσjb]
      exact hall_zero _
    · rw [hσjb, hAdm.1 v _ a a]
      exact hall_zero _
  rw [hsum_zero] at heq
  exact zero_ne_one heq

private lemma exists_solves_of_involutions {m c : ℕ} (hm : 1 ≤ m)
    (f : Fin c → Equiv.Perm (Fin (m * 2)))
    (hinv : ∀ (a : Fin c) (v : Fin (m * 2)), f a (f a v) = v)
    (hloop : ∀ (a : Fin c) (v : Fin (m * 2)), f a v ≠ v)
    (hconj : ∀ a : Fin c, ∃ τ : Equiv.Perm (Fin (m * 2)),
      ∀ j : Fin m, f a (τ (pairVertex m j 0)) = τ (pairVertex m j 1))
    (hmono : ∀ (x : Fin (m * 2) → Fin c) (σ : Equiv.Perm (Fin (m * 2))),
      (∀ j : Fin m,
        x (σ (pairVertex m j 0)) = x (σ (pairVertex m j 1)) ∧
          σ (pairVertex m j 1) = f (x (σ (pairVertex m j 0))) (σ (pairVertex m j 0))) →
        ∀ i k : Fin (m * 2), x i = x k) :
    ∃ ω : Fin (m * 2) → Fin (m * 2) → Fin c → Fin c → ℂ,
      Admissible m c ω ∧ Solves m c ω := by
  let std : Equiv.Perm (Fin (m * 2)) :=
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin m)) (Equiv.swap (0 : Fin 2) 1)).trans finProdFinEquiv)
  have hstd0 : ∀ j : Fin m, std (pairVertex m j 0) = pairVertex m j 1 := by
    intro j
    change finProdFinEquiv (Equiv.prodCongr (Equiv.refl (Fin m)) (Equiv.swap (0 : Fin 2) 1)
      (finProdFinEquiv.symm (finProdFinEquiv (j, 0)))) = finProdFinEquiv (j, 1)
    simp
  have hstd1 : ∀ j : Fin m, std (pairVertex m j 1) = pairVertex m j 0 := by
    intro j
    change finProdFinEquiv (Equiv.prodCongr (Equiv.refl (Fin m)) (Equiv.swap (0 : Fin 2) 1)
      (finProdFinEquiv.symm (finProdFinEquiv (j, 1)))) = finProdFinEquiv (j, 0)
    simp
  let Sstd : Finset (Equiv.Perm (Fin (m * 2))) :=
    Finset.univ.filter fun σ => ∀ j : Fin m, σ (pairVertex m j 1) = std (σ (pairVertex m j 0))
  have h1_mem : (1 : Equiv.Perm (Fin (m * 2))) ∈ Sstd := by
    simp only [Sstd, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.one_apply]
    intro j
    exact (hstd0 j).symm
  have hSstd_pos : 0 < Sstd.card := Finset.card_pos.mpr ⟨1, h1_mem⟩
  have hcard_eq : ∀ a : Fin c,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (m * 2)) =>
        ∀ j : Fin m, σ (pairVertex m j 1) = f a (σ (pairVertex m j 0))).card = Sstd.card := by
    intro a
    obtain ⟨τ, hτ0⟩ := hconj a
    have hτ_all : ∀ u : Fin (m * 2), f a (τ u) = τ (std u) := by
      intro u
      obtain ⟨j, b, hjb⟩ := exists_pairVertex_eq m u
      rw [← hjb]
      rcases fin2_eq_zero_or_one b with rfl | rfl
      · rw [hstd0 j]
        exact hτ0 j
      · rw [hstd1 j, ← hτ0 j, hinv a]
    symm
    refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Sstd, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro j
      simp only [Equiv.Perm.mul_apply]
      rw [hτ_all, hσ j]
    · intro σ₁ _ σ₂ _ hmul
      exact mul_left_cancel hmul
    · intro σ' hσ'
      refine ⟨τ⁻¹ * σ', ?_, by simp⟩
      simp only [Sstd, Finset.mem_filter, Finset.mem_univ, true_and] at hσ' ⊢
      intro j
      simp only [Equiv.Perm.mul_apply]
      apply τ.injective
      have h1 : τ (τ⁻¹ (σ' (pairVertex m j 1))) = σ' (pairVertex m j 1) :=
        τ.apply_symm_apply _
      have h2 : τ (std (τ⁻¹ (σ' (pairVertex m j 0)))) = f a (σ' (pairVertex m j 0)) := by
        rw [← hτ_all]
        exact congrArg (f a) (τ.apply_symm_apply _)
      rw [h1, h2]
      exact hσ' j
  let K : ℝ := (Sstd.card : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr hSstd_pos
  let r : ℝ := (K ^ (1 / (m : ℝ)))⁻¹
  have hr_pow : K * r ^ m = 1 := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (K ^ (1 / (m : ℝ))) ^ m = K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hK_pos),
        one_div_mul_cancel hm_ne, Real.rpow_one]
    dsimp [r]
    rw [inv_pow, hpow, mul_inv_cancel₀ (ne_of_gt hK_pos)]
  let α : ℂ := (r : ℂ)
  have hα_pow : (Sstd.card : ℂ) * α ^ m = 1 := by
    have hc := congrArg (Complex.ofReal) hr_pow
    simpa only [K, α, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_one] using hc
  let ω : Fin (m * 2) → Fin (m * 2) → Fin c → Fin c → ℂ :=
    fun v w a b => if a = b ∧ w = f a v then α else 0
  refine ⟨ω, ⟨?_, ?_⟩, ?_⟩
  · intro v w a b
    dsimp only [ω]
    have hiff : (b = a ∧ v = f b w) ↔ (a = b ∧ w = f a v) := by
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, (hinv b w).symm⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, (hinv a v).symm⟩
    by_cases h : a = b ∧ w = f a v
    · rw [if_pos h, if_pos (hiff.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]
  · intro v a b
    dsimp only [ω]
    rw [if_neg]
    rintro ⟨_, hv⟩
    exact hloop a v hv.symm
  · intro x
    have hprod : ∀ σ : Equiv.Perm (Fin (m * 2)),
        (∏ j : Fin m,
          ω (σ (pairVertex m j 0)) (σ (pairVertex m j 1))
            (x (σ (pairVertex m j 0))) (x (σ (pairVertex m j 1)))) =
        if ∀ j : Fin m,
          x (σ (pairVertex m j 0)) = x (σ (pairVertex m j 1)) ∧
            σ (pairVertex m j 1) = f (x (σ (pairVertex m j 0))) (σ (pairVertex m j 0))
        then α ^ m else 0 := by
      intro σ
      by_cases hall : ∀ j : Fin m,
          x (σ (pairVertex m j 0)) = x (σ (pairVertex m j 1)) ∧
            σ (pairVertex m j 1) = f (x (σ (pairVertex m j 0))) (σ (pairVertex m j 0))
      · rw [if_pos hall]
        have hp : ∀ j ∈ (Finset.univ : Finset (Fin m)),
            ω (σ (pairVertex m j 0)) (σ (pairVertex m j 1))
              (x (σ (pairVertex m j 0))) (x (σ (pairVertex m j 1))) = α := by
          intro j _
          exact if_pos (hall j)
        rw [Finset.prod_congr rfl hp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · rw [if_neg hall]
        obtain ⟨j₀, hj₀⟩ := Classical.not_forall.mp hall
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
    simp_rw [hprod]
    by_cases hconst : ∀ i k : Fin (m * 2), x i = x k
    · rw [if_pos hconst]
      let v₀ : Fin (m * 2) := ⟨0, by omega⟩
      let a₀ : Fin c := x v₀
      have hx_eq : ∀ v : Fin (m * 2), x v = a₀ := fun v => hconst v v₀
      have hcond_iff : ∀ σ : Equiv.Perm (Fin (m * 2)),
          (∀ j : Fin m,
            x (σ (pairVertex m j 0)) = x (σ (pairVertex m j 1)) ∧
              σ (pairVertex m j 1) = f (x (σ (pairVertex m j 0))) (σ (pairVertex m j 0))) ↔
          (∀ j : Fin m, σ (pairVertex m j 1) = f a₀ (σ (pairVertex m j 0))) := by
        intro σ
        simp only [hx_eq, true_and]
      simp_rw [hcond_iff]
      rw [← Finset.sum_filter, Finset.sum_const, hcard_eq a₀, nsmul_eq_mul, hα_pow]
    · rw [if_neg hconst]
      refine Finset.sum_eq_zero fun σ _ => if_neg fun hall => hconst (hmono x σ hall)

private lemma exists_solves_one (c : ℕ) :
    ∃ ω : Fin (1 * 2) → Fin (1 * 2) → Fin c → Fin c → ℂ,
      Admissible 1 c ω ∧ Solves 1 c ω := by
  let std : Equiv.Perm (Fin (1 * 2)) :=
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin 1)) (Equiv.swap (0 : Fin 2) 1)).trans finProdFinEquiv)
  have hstd0 : std (pairVertex 1 0 0) = pairVertex 1 0 1 := by
    change finProdFinEquiv (Equiv.prodCongr (Equiv.refl (Fin 1)) (Equiv.swap (0 : Fin 2) 1)
      (finProdFinEquiv.symm (finProdFinEquiv (0, 0)))) = finProdFinEquiv (0, 1)
    simp
  have hstd1 : std (pairVertex 1 0 1) = pairVertex 1 0 0 := by
    change finProdFinEquiv (Equiv.prodCongr (Equiv.refl (Fin 1)) (Equiv.swap (0 : Fin 2) 1)
      (finProdFinEquiv.symm (finProdFinEquiv (0, 1)))) = finProdFinEquiv (0, 0)
    simp
  refine exists_solves_of_involutions (le_refl 1) (fun _ => std) ?_ ?_ ?_ ?_
  · intro _ v
    obtain ⟨j, b, hjb⟩ := exists_pairVertex_eq 1 v
    have hj0 : j = 0 := Subsingleton.elim j 0
    rw [← hjb, hj0]
    rcases fin2_eq_zero_or_one b with rfl | rfl
    · rw [hstd0, hstd1]
    · rw [hstd1, hstd0]
  · intro _ v
    obtain ⟨j, b, hjb⟩ := exists_pairVertex_eq 1 v
    have hj0 : j = 0 := Subsingleton.elim j 0
    rw [← hjb, hj0]
    rcases fin2_eq_zero_or_one b with rfl | rfl
    · rw [hstd0]
      exact (pairVertex_zero_ne_one 1 0).symm
    · rw [hstd1]
      exact pairVertex_zero_ne_one 1 0
  · intro _
    refine ⟨Equiv.refl _, fun j => ?_⟩
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    exact hstd0
  · intro x σ h i k
    have h0 := (h 0).1
    have h_eq : ∀ v : Fin (1 * 2), x v = x (σ (pairVertex 1 0 0)) := by
      intro v
      obtain ⟨j, b, hjb⟩ := exists_pairVertex_eq 1 (σ.symm v)
      have hj0 : j = 0 := Subsingleton.elim j 0
      have hv : v = σ (pairVertex 1 0 b) := by
        rw [← hj0, hjb, Equiv.apply_symm_apply]
      rw [hv]
      rcases fin2_eq_zero_or_one b with rfl | rfl
      · rfl
      · exact h0.symm
    rw [h_eq i, h_eq k]

private lemma finRotate_ne_self {n : ℕ} (j : Fin (n + 2)) : finRotate (n + 2) j ≠ j := by
  intro h
  have hc := coe_finRotate j
  rw [h] at hc
  split_ifs at hc with hlast
  · have hj : (j : ℕ) = n + 1 := by simp [hlast]
    omega
  · omega

private lemma const_of_finRotate_eq {n : ℕ} {α : Type} (g : Fin (n + 2) → α)
    (h : ∀ j : Fin (n + 2), g (finRotate (n + 2) j) = g j) :
    ∀ i k : Fin (n + 2), g i = g k := by
  have hzero : ∀ (t : ℕ) (ht : t < n + 2), g ⟨t, ht⟩ = g 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      rfl
    | succ t ih =>
      intro ht
      have ht' : t < n + 1 := by omega
      have hrot : finRotate (n + 2) ⟨t, ht'.trans_le (Nat.le_succ (n + 1))⟩ = ⟨t + 1, ht⟩ :=
        finRotate_of_lt ht'
      rw [← hrot, h, ih (ht'.trans_le (Nat.le_succ (n + 1)))]
  intro i k
  rw [← Fin.eta i i.isLt, ← Fin.eta k k.isLt, hzero i.val i.isLt, hzero k.val k.isLt]

private lemma exists_solves_two_colors (m : ℕ) (hm : 1 ≤ m) :
    ∃ ω : Fin (m * 2) → Fin (m * 2) → Fin 2 → Fin 2 → ℂ,
      Admissible m 2 ω ∧ Solves m 2 ω := by
  by_cases hm1 : m = 1
  · subst hm1
    exact exists_solves_one 2
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 2 := ⟨m - 2, by omega⟩
    let std : Equiv.Perm (Fin ((n + 2) * 2)) :=
      finProdFinEquiv.symm.trans
        ((Equiv.prodCongr (Equiv.refl (Fin (n + 2))) (Equiv.swap (0 : Fin 2) 1)).trans
          finProdFinEquiv)
    have hstd0 : ∀ j : Fin (n + 2), std (pairVertex (n + 2) j 0) = pairVertex (n + 2) j 1 := by
      intro j
      change finProdFinEquiv (Equiv.prodCongr (Equiv.refl (Fin (n + 2))) (Equiv.swap (0 : Fin 2) 1)
        (finProdFinEquiv.symm (finProdFinEquiv (j, 0)))) = finProdFinEquiv (j, 1)
      simp
    have hstd1 : ∀ j : Fin (n + 2), std (pairVertex (n + 2) j 1) = pairVertex (n + 2) j 0 := by
      intro j
      change finProdFinEquiv (Equiv.prodCongr (Equiv.refl (Fin (n + 2))) (Equiv.swap (0 : Fin 2) 1)
        (finProdFinEquiv.symm (finProdFinEquiv (j, 1)))) = finProdFinEquiv (j, 0)
      simp
    have hstd_inv : ∀ v : Fin ((n + 2) * 2), std (std v) = v := by
      intro v
      obtain ⟨j, b, hjb⟩ := exists_pairVertex_eq (n + 2) v
      rw [← hjb]
      rcases fin2_eq_zero_or_one b with rfl | rfl
      · rw [hstd0, hstd1]
      · rw [hstd1, hstd0]
    have hstd_loop : ∀ v : Fin ((n + 2) * 2), std v ≠ v := by
      intro v
      obtain ⟨j, b, hjb⟩ := exists_pairVertex_eq (n + 2) v
      rw [← hjb]
      rcases fin2_eq_zero_or_one b with rfl | rfl
      · rw [hstd0]
        exact (pairVertex_zero_ne_one (n + 2) j).symm
      · rw [hstd1]
        exact pairVertex_zero_ne_one (n + 2) j
    let rotPair : Equiv.Perm (Fin (n + 2) × Fin 2) := {
      toFun := fun p => if p.2 = 0 then (p.1, 1) else (finRotate (n + 2) p.1, 0)
      invFun := fun p => if p.2 = 1 then (p.1, 0) else ((finRotate (n + 2)).symm p.1, 1)
      left_inv := fun ⟨j, b⟩ => by
        rcases fin2_eq_zero_or_one b with rfl | rfl <;> simp
      right_inv := fun ⟨j, b⟩ => by
        rcases fin2_eq_zero_or_one b with rfl | rfl <;> simp
    }
    let τ₁ : Equiv.Perm (Fin ((n + 2) * 2)) :=
      finProdFinEquiv.symm.trans (rotPair.trans finProdFinEquiv)
    let τ : Fin 2 → Equiv.Perm (Fin ((n + 2) * 2)) := fun a => if a = 0 then 1 else τ₁
    let f : Fin 2 → Equiv.Perm (Fin ((n + 2) * 2)) := fun a => τ a * std * (τ a).symm
    have hf_inv : ∀ (a : Fin 2) (v : Fin ((n + 2) * 2)), f a (f a v) = v := by
      intro a v
      simp only [f, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, hstd_inv, Equiv.apply_symm_apply]
    have hf_loop : ∀ (a : Fin 2) (v : Fin ((n + 2) * 2)), f a v ≠ v := by
      intro a v hv
      simp only [f, Equiv.Perm.mul_apply] at hv
      have h' : std ((τ a).symm v) = (τ a).symm v :=
        (τ a).injective (hv.trans ((τ a).apply_symm_apply v).symm)
      exact hstd_loop _ h'
    have hf0_0 : ∀ j : Fin (n + 2), f 0 (pairVertex (n + 2) j 0) = pairVertex (n + 2) j 1 := by
      intro j
      simp only [f, τ, ↓reduceIte]
      exact hstd0 j
    have hf0_1 : ∀ j : Fin (n + 2), f 0 (pairVertex (n + 2) j 1) = pairVertex (n + 2) j 0 := by
      intro j
      simp only [f, τ, ↓reduceIte]
      exact hstd1 j
    have hτ₁_0 : ∀ j : Fin (n + 2), τ₁ (pairVertex (n + 2) j 0) = pairVertex (n + 2) j 1 := by
      intro j
      change finProdFinEquiv (rotPair (finProdFinEquiv.symm (finProdFinEquiv (j, 0)))) =
        finProdFinEquiv (j, 1)
      simp [rotPair]
    have hτ₁_1 : ∀ j : Fin (n + 2),
        τ₁ (pairVertex (n + 2) j 1) = pairVertex (n + 2) (finRotate (n + 2) j) 0 := by
      intro j
      change finProdFinEquiv (rotPair (finProdFinEquiv.symm (finProdFinEquiv (j, 1)))) =
        finProdFinEquiv (finRotate (n + 2) j, 0)
      simp [rotPair]
    have hf1_1 : ∀ j : Fin (n + 2),
        f 1 (pairVertex (n + 2) j 1) = pairVertex (n + 2) (finRotate (n + 2) j) 0 := by
      intro j
      rw [← hτ₁_0 j]
      simp only [f, τ, one_ne_zero, ↓reduceIte, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
      rw [hstd0 j, hτ₁_1 j]
    have hf1_rot0 : ∀ j : Fin (n + 2),
        f 1 (pairVertex (n + 2) (finRotate (n + 2) j) 0) = pairVertex (n + 2) j 1 := by
      intro j
      rw [← hf1_1 j, hf_inv 1]
    refine exists_solves_of_involutions (by omega) f hf_inv hf_loop ?_ ?_
    · intro a
      refine ⟨τ a, fun j => ?_⟩
      simp only [f, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, hstd0]
    · intro x σ h
      let pσ : Equiv.Perm (Fin ((n + 2) * 2)) := σ * std * σ.symm
      have hpσ_inv : ∀ w : Fin ((n + 2) * 2), pσ (pσ w) = w := by
        intro w
        simp only [pσ, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, hstd_inv,
          Equiv.apply_symm_apply]
      have hpσ_prop : ∀ w : Fin ((n + 2) * 2), x (pσ w) = x w ∧ pσ w = f (x w) w := by
        intro w
        obtain ⟨k, b, hkb⟩ := exists_pairVertex_eq (n + 2) (σ.symm w)
        have hw : w = σ (pairVertex (n + 2) k b) := by
          rw [hkb, Equiv.apply_symm_apply]
        rcases fin2_eq_zero_or_one b with rfl | rfl
        · have hp : pσ w = σ (pairVertex (n + 2) k 1) := by
            rw [hw]
            simp only [pσ, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, hstd0]
          rw [hp, hw]
          exact ⟨(h k).1.symm, (h k).2⟩
        · have hp : pσ w = σ (pairVertex (n + 2) k 0) := by
            rw [hw]
            simp only [pσ, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, hstd1]
          rw [hp, hw]
          refine ⟨(h k).1, ?_⟩
          rw [← (h k).1, (h k).2, hf_inv]
      have hstep : ∀ j : Fin (n + 2),
          x (pairVertex (n + 2) j 0) = x (pairVertex (n + 2) j 1) ∧
            x (pairVertex (n + 2) (finRotate (n + 2) j) 1) = x (pairVertex (n + 2) j 1) := by
        intro j
        let w₀ := pairVertex (n + 2) j 0
        let w₁ := pairVertex (n + 2) j 1
        let r₀ := pairVertex (n + 2) (finRotate (n + 2) j) 0
        let r₁ := pairVertex (n + 2) (finRotate (n + 2) j) 1
        rcases fin2_eq_zero_or_one (x w₁) with hxw₁ | hxw₁
        · have hp_w₁ : pσ w₁ = w₀ := by
            rw [(hpσ_prop w₁).2, hxw₁]
            exact hf0_1 j
          have hxw₀ : x w₀ = 0 := by
            rw [← hp_w₁, (hpσ_prop w₁).1, hxw₁]
          have hxr₀ : x r₀ = 0 := by
            rcases fin2_eq_zero_or_one (x r₀) with h0 | h1
            · exact h0
            · exfalso
              have hp_r₀ : pσ r₀ = w₁ := by
                rw [(hpσ_prop r₀).2, h1]
                exact hf1_rot0 j
              have hrw : r₀ = w₀ := by
                calc
                  r₀ = pσ (pσ r₀) := (hpσ_inv r₀).symm
                  _ = pσ w₁ := congrArg pσ hp_r₀
                  _ = w₀ := hp_w₁
              exact finRotate_ne_self j (pairVertex_inj hrw).1
          have hp_r₀ : pσ r₀ = r₁ := by
            rw [(hpσ_prop r₀).2, hxr₀]
            exact hf0_0 (finRotate (n + 2) j)
          have hxr₁ : x r₁ = 0 := by
            rw [← hp_r₀, (hpσ_prop r₀).1, hxr₀]
          exact ⟨hxw₀.trans hxw₁.symm, hxr₁.trans hxw₁.symm⟩
        · have hp_w₁ : pσ w₁ = r₀ := by
            rw [(hpσ_prop w₁).2, hxw₁]
            exact hf1_1 j
          have hxw₀ : x w₀ = 1 := by
            rcases fin2_eq_zero_or_one (x w₀) with h0 | h1
            · exfalso
              have hp_w₀ : pσ w₀ = w₁ := by
                rw [(hpσ_prop w₀).2, h0]
                exact hf0_0 j
              have hw10 : x w₁ = 0 := by
                rw [← hp_w₀, (hpσ_prop w₀).1, h0]
              exact absurd (hw10.symm.trans hxw₁) (by decide)
            · exact h1
          have hxr₁ : x r₁ = 1 := by
            rcases fin2_eq_zero_or_one (x r₁) with h0 | h1
            · exfalso
              have hp_r₁ : pσ r₁ = r₀ := by
                rw [(hpσ_prop r₁).2, h0]
                exact hf0_1 (finRotate (n + 2) j)
              have hrw : r₁ = w₁ := pσ.injective (hp_r₁.trans hp_w₁.symm)
              exact finRotate_ne_self j (pairVertex_inj hrw).1
            · exact h1
          exact ⟨hxw₀.trans hxw₁.symm, hxr₁.trans hxw₁.symm⟩
      have hcol1_const : ∀ j₁ j₂ : Fin (n + 2),
          x (pairVertex (n + 2) j₁ 1) = x (pairVertex (n + 2) j₂ 1) :=
        const_of_finRotate_eq (fun j => x (pairVertex (n + 2) j 1)) (fun j => (hstep j).2)
      have hall_eq : ∀ v : Fin ((n + 2) * 2), x v = x (pairVertex (n + 2) 0 1) := by
        intro v
        obtain ⟨j, b, hjb⟩ := exists_pairVertex_eq (n + 2) v
        rw [← hjb]
        rcases fin2_eq_zero_or_one b with rfl | rfl
        · exact ((hstep j).1).trans (hcol1_const j 0)
        · exact hcol1_const j 0
      intro i k
      rw [hall_eq i, hall_eq k]

private lemma exists_solves_le_two_colors (m c : ℕ) (hm : 1 ≤ m) (hc : c ≤ 2) :
    ∃ ω : Fin (m * 2) → Fin (m * 2) → Fin c → Fin c → ℂ,
      Admissible m c ω ∧ Solves m c ω :=
  solvable_mono_colors hc (exists_solves_two_colors m hm)

private lemma fin4_exhaust {u₀ w₀ u₁ z v₁ : Fin (2 * 2)}
    (h01 : u₀ ≠ w₀) (h02 : u₀ ≠ u₁) (h12 : w₀ ≠ u₁)
    (hz0 : z ≠ u₀) (hz1 : z ≠ w₀) (hz2 : z ≠ u₁)
    (hv0 : v₁ ≠ u₀) (hv1 : v₁ ≠ w₀) (hv2 : v₁ ≠ u₁) : z = v₁ := by
  have h01' : u₀.val ≠ w₀.val := fun h => h01 (Fin.ext h)
  have h02' : u₀.val ≠ u₁.val := fun h => h02 (Fin.ext h)
  have h12' : w₀.val ≠ u₁.val := fun h => h12 (Fin.ext h)
  have hz0' : z.val ≠ u₀.val := fun h => hz0 (Fin.ext h)
  have hz1' : z.val ≠ w₀.val := fun h => hz1 (Fin.ext h)
  have hz2' : z.val ≠ u₁.val := fun h => hz2 (Fin.ext h)
  have hv0' : v₁.val ≠ u₀.val := fun h => hv0 (Fin.ext h)
  have hv1' : v₁.val ≠ w₀.val := fun h => hv1 (Fin.ext h)
  have hv2' : v₁.val ≠ u₁.val := fun h => hv2 (Fin.ext h)
  exact Fin.ext (by omega)

private lemma exists_solves_two_three :
    ∃ ω : Fin (2 * 2) → Fin (2 * 2) → Fin 3 → Fin 3 → ℂ,
      Admissible 2 3 ω ∧ Solves 2 3 ω := by
  let std : Equiv.Perm (Fin (2 * 2)) :=
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.swap (0 : Fin 2) 1)).trans finProdFinEquiv)
  have hstd0 : ∀ j : Fin 2, std (pairVertex 2 j 0) = pairVertex 2 j 1 := by
    intro j
    change finProdFinEquiv (Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.swap (0 : Fin 2) 1)
      (finProdFinEquiv.symm (finProdFinEquiv (j, 0)))) = finProdFinEquiv (j, 1)
    simp
  have hstd1 : ∀ j : Fin 2, std (pairVertex 2 j 1) = pairVertex 2 j 0 := by
    intro j
    change finProdFinEquiv (Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.swap (0 : Fin 2) 1)
      (finProdFinEquiv.symm (finProdFinEquiv (j, 1)))) = finProdFinEquiv (j, 0)
    simp
  have hstd_inv : ∀ v : Fin (2 * 2), std (std v) = v := by
    intro v
    obtain ⟨j, b, hjb⟩ := exists_pairVertex_eq 2 v
    rw [← hjb]
    rcases fin2_eq_zero_or_one b with rfl | rfl
    · rw [hstd0, hstd1]
    · rw [hstd1, hstd0]
  have hstd_loop : ∀ v : Fin (2 * 2), std v ≠ v := by
    intro v
    obtain ⟨j, b, hjb⟩ := exists_pairVertex_eq 2 v
    rw [← hjb]
    rcases fin2_eq_zero_or_one b with rfl | rfl
    · rw [hstd0]
      exact (pairVertex_zero_ne_one 2 j).symm
    · rw [hstd1]
      exact pairVertex_zero_ne_one 2 j
  let p₀₀ : Fin (2 * 2) := pairVertex 2 0 0
  let p₀₁ : Fin (2 * 2) := pairVertex 2 0 1
  let p₁₀ : Fin (2 * 2) := pairVertex 2 1 0
  let p₁₁ : Fin (2 * 2) := pairVertex 2 1 1
  let τ : Fin 3 → Equiv.Perm (Fin (2 * 2)) :=
    fun a => if a = 0 then 1 else if a = 1 then Equiv.swap p₀₁ p₁₀ else Equiv.swap p₀₁ p₁₁
  let f : Fin 3 → Equiv.Perm (Fin (2 * 2)) := fun a => τ a * std * (τ a).symm
  have hf_inv : ∀ (a : Fin 3) (v : Fin (2 * 2)), f a (f a v) = v := by
    intro a v
    simp only [f, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, hstd_inv, Equiv.apply_symm_apply]
  have hf_loop : ∀ (a : Fin 3) (v : Fin (2 * 2)), f a v ≠ v := by
    intro a v hv
    simp only [f, Equiv.Perm.mul_apply] at hv
    have h' : std ((τ a).symm v) = (τ a).symm v :=
      (τ a).injective (hv.trans ((τ a).apply_symm_apply v).symm)
    exact hstd_loop _ h'
  have hp00_ne_01 : p₀₀ ≠ p₀₁ := pairVertex_zero_ne_one 2 0
  have hp00_ne_10 : p₀₀ ≠ p₁₀ := fun h => absurd (pairVertex_inj h).1 (by decide)
  have hp00_ne_11 : p₀₀ ≠ p₁₁ := fun h => absurd (pairVertex_inj h).1 (by decide)
  have hp01_ne_10 : p₀₁ ≠ p₁₀ := fun h => absurd (pairVertex_inj h).1 (by decide)
  have hp01_ne_11 : p₀₁ ≠ p₁₁ := fun h => absurd (pairVertex_inj h).1 (by decide)
  have hp10_ne_11 : p₁₀ ≠ p₁₁ := pairVertex_zero_ne_one 2 1
  have hf0_p00 : f 0 p₀₀ = p₀₁ := by
    simp only [f, τ, ↓reduceIte]
    exact hstd0 0
  have hf1_p00 : f 1 p₀₀ = p₁₀ := by
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [f, τ, h10, ↓reduceIte, Equiv.Perm.mul_apply, Equiv.symm_swap]
    rw [Equiv.swap_apply_of_ne_of_ne hp00_ne_01 hp00_ne_10, hstd0 0, Equiv.swap_apply_left]
  have hf2_p00 : f 2 p₀₀ = p₁₁ := by
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [f, τ, h20, h21, ↓reduceIte, Equiv.Perm.mul_apply, Equiv.symm_swap]
    rw [Equiv.swap_apply_of_ne_of_ne hp00_ne_01 hp00_ne_11, hstd0 0, Equiv.swap_apply_left]
  have hf_eq_of_apply_eq : ∀ (a b : Fin 3) (w : Fin (2 * 2)), f a w = f b w → a = b := by
    intro a b w hfw
    have hfp00 : f a p₀₀ = f b p₀₀ := by
      by_cases hw1 : p₀₀ = w
      · rw [hw1, hfw]
      · by_cases hw2 : p₀₀ = f a w
        · rw [hw2, hf_inv a w, hfw, hf_inv b w]
        · have hw_ne_faw : w ≠ f a w := (hf_loop a w).symm
          have ha_ne_w : f a p₀₀ ≠ w := fun h => hw2 (by rw [← h, hf_inv])
          have ha_ne_faw : f a p₀₀ ≠ f a w := fun h => hw1 ((f a).injective h)
          have hb_ne_w : f b p₀₀ ≠ w := fun h => hw2 (by rw [hfw, ← h, hf_inv])
          have hb_ne_faw : f b p₀₀ ≠ f a w := by
            rw [hfw]
            exact fun h => hw1 ((f b).injective h)
          exact fin4_exhaust hw_ne_faw (Ne.symm hw1) (Ne.symm hw2)
            ha_ne_w ha_ne_faw (hf_loop a p₀₀)
            hb_ne_w hb_ne_faw (hf_loop b p₀₀)
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
    · rfl
    · rw [hf0_p00, hf1_p00] at hfp00; exact absurd hfp00 hp01_ne_10
    · rw [hf0_p00, hf2_p00] at hfp00; exact absurd hfp00 hp01_ne_11
    · rw [hf1_p00, hf0_p00] at hfp00; exact absurd hfp00 hp01_ne_10.symm
    · rfl
    · rw [hf1_p00, hf2_p00] at hfp00; exact absurd hfp00 hp10_ne_11
    · rw [hf2_p00, hf0_p00] at hfp00; exact absurd hfp00 hp01_ne_11.symm
    · rw [hf2_p00, hf1_p00] at hfp00; exact absurd hfp00 hp10_ne_11.symm
    · rfl
  refine exists_solves_of_involutions (by decide) f hf_inv hf_loop ?_ ?_
  · intro a
    refine ⟨τ a, fun j => ?_⟩
    simp only [f, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, hstd0]
  · intro x σ h
    let u₀ := σ p₀₀
    let v₀ := σ p₀₁
    let u₁ := σ p₁₀
    let v₁ := σ p₁₁
    have h0 := h 0
    have h1 := h 1
    change x u₀ = x v₀ ∧ v₀ = f (x u₀) u₀ at h0
    change x u₁ = x v₁ ∧ v₁ = f (x u₁) u₁ at h1
    have hu0_v0 : u₀ ≠ v₀ := σ.injective.ne hp00_ne_01
    have hu0_u1 : u₀ ≠ u₁ := σ.injective.ne hp00_ne_10
    have hv0_u1 : v₀ ≠ u₁ := σ.injective.ne hp01_ne_10
    have hv1_u0 : v₁ ≠ u₀ := σ.injective.ne hp00_ne_11.symm
    have hv1_v0 : v₁ ≠ v₀ := σ.injective.ne hp01_ne_11.symm
    have hv1_u1 : v₁ ≠ u₁ := σ.injective.ne hp10_ne_11.symm
    let z := f (x u₀) u₁
    have hz_u0 : z ≠ u₀ := by
      intro hz
      have hfu0 : u₁ = f (x u₀) u₀ := by
        calc
          u₁ = f (x u₀) z := (hf_inv (x u₀) u₁).symm
          _ = f (x u₀) u₀ := congrArg (f (x u₀)) hz
      exact hv0_u1 (h0.2.trans hfu0.symm)
    have hz_v0 : z ≠ v₀ := by
      rw [h0.2]
      exact (f (x u₀)).injective.ne hu0_u1.symm
    have hz_u1 : z ≠ u₁ := hf_loop (x u₀) u₁
    have hzv1 : f (x u₀) u₁ = f (x u₁) u₁ := by
      rw [← h1.2]
      exact fin4_exhaust hu0_v0 hu0_u1 hv0_u1 hz_u0 hz_v0 hz_u1 hv1_u0 hv1_v0 hv1_u1
    have ha_eq : x u₀ = x u₁ := hf_eq_of_apply_eq (x u₀) (x u₁) u₁ hzv1
    have hall : ∀ w : Fin (2 * 2), x w = x u₀ := by
      intro w
      obtain ⟨j, b, hjb⟩ := exists_pairVertex_eq 2 (σ.symm w)
      have hw : w = σ (pairVertex 2 j b) := by
        rw [hjb, Equiv.apply_symm_apply]
      rw [hw]
      rcases fin2_eq_zero_or_one j with rfl | rfl <;> rcases fin2_eq_zero_or_one b with rfl | rfl
      · rfl
      · exact h0.1.symm
      · exact ha_eq.symm
      · exact h1.1.symm.trans ha_eq.symm
    intro i k
    rw [hall i, hall k]

/-- Non-existence of an admissible solution to the Krenn-Engelhardt equation system in the
minimal 4-color 4-vertex case (`m = 2, c = 4`). -/
def H1 : Prop :=
  ¬ ∃ ω : Fin (2 * 2) → Fin (2 * 2) → Fin 4 → Fin 4 → ℂ,
    Admissible 2 4 ω ∧ Solves 2 4 ω

/-- Non-existence of an admissible solution to the Krenn-Engelhardt equation system along the
3-color slice (`3 ≤ m, c = 3`). -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    ¬ ∃ ω : Fin (m * 2) → Fin (m * 2) → Fin 3 → Fin 3 → ℂ,
      Admissible m 3 ω ∧ Solves m 3 ω

theorem main : H1 → H2 → type_of% @OMA.S_mo_341983.main := by
  intro h1 h2 m c hm hc hne hsol
  by_cases hm2 : m = 2
  · subst hm2
    have hc_ne_3 : c ≠ 3 := fun hc3 => hne (congrArg (Prod.mk 2) hc3)
    have hc4 : 4 ≤ c := by omega
    exact h1 (solvable_mono_colors hc4 hsol)
  · have hm3 : 3 ≤ m := by omega
    exact h2 m hm3 (solvable_mono_colors hc hsol)

end OMA.R_mo_341983_R1
