import OMAReductions.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1_H1_R1
import Mathlib

-- Proof of wp-froberg-conjecture-on-the-hilbert-functions-of-a-set-of-forms.R1.H1.R1.H1
-- Complete proof of Ralf Froberg's bivariate theorem (n = 2, 1985) via power-linear forms
-- and Hasse-derivative apolarity.

/-!
Complete unconditional proof of the bivariate Froberg theorem (`n = 2` and `1 ≤ r`, Ralf Froberg,
1985, Math. Scand. 56: 117-144) on
`OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1_H1_R1.H1`.

Given `1 ≤ r` and positive degrees `d : Fin r → ℕ` (`∀ i, 1 ≤ d i`), we take the power-linear forms
`f i = (X 0 + C (i.1 : ℂ) * X 1) ^ (d i)` in `MvPolynomial (Fin 2) ℂ`:
1. Combinatorial truncation identity (`expected_two_eq`):
   For all `j : ℕ`, with `activeDegSum d j = ∑ i ∈ univ.filter (fun i => d i ≤ j), (j + 1 - d i)`,
   `expected 2 d j = max 0 ((j + 1 : ℤ) - (activeDegSum d j : ℤ))`.
2. Hasse-derivative apolarity (`hilbertFn_powerLinear_eq`):
   Pairing `Polynomial.degreeLT ℂ (j + 1)` with `homogeneousSubmodule (Fin 2) ℂ j` via scaled
   binomial coefficients identifies the dual annihilator of the degree-`j` ideal slice with
   polynomials of degree `< j + 1` divisible by
   `∏ i ∈ univ.filter (fun i => d i ≤ j), (X - C (i.1 : ℂ)) ^ (j + 1 - d i)`, whose vector-space
   dimension is `max 0 ((j + 1 : ℤ) - (activeDegSum d j : ℤ))`.
-/

section BivariateFroberg

open MvPolynomial OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

/-! ### Part 1: Combinatorial closed form for `expected 2 d j` -/

/-- Sum of multiplicity bounds `∑_{d i ≤ j} (j + 1 - d i)` governing degree `j` in two variables. -/
private def activeDegSum {r : ℕ} (d : Fin r → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => d i ≤ j), (j + 1 - d i)

private lemma activeDegSum_eq_sum_ite {r : ℕ} (d : Fin r → ℕ) (j : ℕ) :
    activeDegSum d j = ∑ i : Fin r, (if d i ≤ j then j + 1 - d i else 0) := by
  unfold activeDegSum
  rw [Finset.sum_filter]

private lemma activeDegSum_succ {r : ℕ} (d : Fin r → ℕ) (m : ℕ) :
    activeDegSum d (m + 1) =
      activeDegSum d m + (Finset.univ.filter (fun i => d i ≤ m + 1)).card := by
  rw [activeDegSum_eq_sum_ite, activeDegSum_eq_sum_ite, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> omega

/-- Untruncated Hermite-apolarity integer expression `(j + 1) - activeDegSum d j`. -/
private def hermiteVal {r : ℕ} (d : Fin r → ℕ) (j : ℕ) : ℤ :=
  (j + 1 : ℤ) - (activeDegSum d j : ℤ)

private lemma hermiteVal_antitone_step {r : ℕ} {d : Fin r → ℕ} {i₁ : Fin r} {m : ℕ}
    (hdi : d i₁ ≤ m + 1) :
    hermiteVal d (m + 1) ≤ hermiteVal d m := by
  unfold hermiteVal
  rw [activeDegSum_succ]
  have hmem : i₁ ∈ Finset.univ.filter (fun i => d i ≤ m + 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hdi⟩
  have hpos : 1 ≤ (Finset.univ.filter (fun i => d i ≤ m + 1)).card :=
    Finset.card_pos.mpr ⟨i₁, hmem⟩
  push_cast
  omega

private lemma hermiteVal_antitone_from {r : ℕ} {d : Fin r → ℕ} {i₁ : Fin r} {k : ℕ}
    (hdk : d i₁ ≤ k + 1) :
    ∀ m : ℕ, k ≤ m → hermiteVal d m ≤ hermiteVal d k
  | 0, hm => by
    have hm0 : k = 0 := by omega
    subst hm0
    exact le_rfl
  | m + 1, hm => by
    by_cases hkm : k = m + 1
    · subst hkm
      exact le_rfl
    · have hle : k ≤ m := by omega
      have hstep : hermiteVal d (m + 1) ≤ hermiteVal d m :=
        hermiteVal_antitone_step (i₁ := i₁) (by omega)
      exact hstep.trans (hermiteVal_antitone_from hdk m hle)

private lemma hermiteVal_pos_below_min {r : ℕ} {d : Fin r → ℕ} {i₁ : Fin r}
    (hmin : ∀ i : Fin r, d i₁ ≤ d i) {k : ℕ} (hk : k < d i₁) :
    0 < hermiteVal d k := by
  have hzero : activeDegSum d k = 0 := by
    rw [activeDegSum_eq_sum_ite]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hgt : ¬ (d i ≤ k) := by
      have hi := hmin i
      omega
    simp [hgt]
  unfold hermiteVal
  rw [hzero]
  omega

private lemma forall_le_hermiteVal_pos_iff {r : ℕ} {d : Fin r → ℕ} {i₁ : Fin r}
    (hmin : ∀ i : Fin r, d i₁ ≤ d i) (j : ℕ) :
    (∀ k ≤ j, 0 < hermiteVal d k) ↔ 0 < hermiteVal d j := by
  refine ⟨fun h => h j le_rfl, fun hj k hkj => ?_⟩
  by_cases hk : k < d i₁
  · exact hermiteVal_pos_below_min hmin hk
  · have hdk : d i₁ ≤ k + 1 := by omega
    have hle := hermiteVal_antitone_from hdk j hkj
    omega

/-- When every pair of distinct indices has degree sum `> m`, `coeffE 2 d m = hermiteVal d m`. -/
private lemma coeffE_two_eq_hermiteVal_of_pair_gt {r : ℕ} (d : Fin r → ℕ) (m : ℕ)
    (hpair : ∀ S : Finset (Fin r), 2 ≤ S.card → m < ∑ i ∈ S, d i) :
    coeffE 2 d m = hermiteVal d m := by
  classical
  unfold coeffE
  let g : Finset (Fin r) → ℤ := fun S =>
    (-1) ^ S.card *
      (if ∑ i ∈ S, d i ≤ m then ((m - ∑ i ∈ S, d i + 2 - 1).choose (2 - 1) : ℤ) else 0)
  change (∑ S : Finset (Fin r), g S) = hermiteVal d m
  let singles : Finset (Finset (Fin r)) := Finset.univ.image (fun i : Fin r => ({i} : Finset (Fin r)))
  have hsub : insert (∅ : Finset (Fin r)) singles ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have hnotmem : (∅ : Finset (Fin r)) ∉ singles := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact Finset.singleton_ne_empty i hi
    rw [Finset.sum_insert hnotmem]
    have hsing : ∑ S ∈ singles, g S = ∑ i : Fin r, g {i} := by
      refine Finset.sum_image (fun i₁ _ i₂ _ h12 => ?_)
      exact Finset.singleton_inj.mp h12
    rw [hsing]
    have hg0 : g ∅ = (m + 1 : ℤ) := by
      dsimp only [g]
      rw [Finset.card_empty, Finset.sum_empty, pow_zero, one_mul, if_pos (Nat.zero_le m)]
      have hm : m - 0 + 2 - 1 = m + 1 := by omega
      rw [hm, Nat.choose_one_right]
      push_cast
      rfl
    have hgi : ∀ i : Fin r, g {i} = -(if d i ≤ m then ((m + 1 - d i : ℕ) : ℤ) else 0) := by
      intro i
      dsimp only [g]
      rw [Finset.card_singleton, Finset.sum_singleton, pow_one]
      split_ifs with hdi
      · have hm : m - d i + 2 - 1 = m + 1 - d i := by omega
        rw [hm, Nat.choose_one_right]
        ring
      · ring
    simp_rw [hgi, Finset.sum_neg_distrib]
    rw [hg0, hermiteVal, activeDegSum_eq_sum_ite, Nat.cast_sum]
    have hcast :
        (∑ x : Fin r, ((if d x ≤ m then m + 1 - d x else 0 : ℕ) : ℤ)) =
          ∑ x : Fin r, (if d x ≤ m then ((m + 1 - d x : ℕ) : ℤ) else 0) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      split_ifs <;> simp
    rw [hcast]
    ring
  · intro S _ hnot
    have hne0 : S ≠ ∅ := fun h0 => hnot (by simp [h0])
    have hne1 : S.card ≠ 1 := by
      intro hc1
      rcases Finset.card_eq_one.mp hc1 with ⟨i, rfl⟩
      exact hnot (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hge1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
    have hge2 : 2 ≤ S.card := by omega
    have hgt : ¬ (∑ i ∈ S, d i ≤ m) := by
      have hp := hpair S hge2
      omega
    dsimp only [g]
    simp [hgt]

/-- Exact closed-form combinatorial formula for `expected 2 d j` across all `1 ≤ r` and `1 ≤ d i`. -/
private lemma expected_two_eq {r : ℕ} (d : Fin r → ℕ) (hr : 1 ≤ r) (hd : ∀ i, 1 ≤ d i) (j : ℕ) :
    expected 2 d j = max 0 (hermiteVal d j) := by
  by_cases hr1 : r = 1
  · subst hr1
    have hcoeff : ∀ m : ℕ, coeffE 2 d m = hermiteVal d m := by
      intro m
      refine coeffE_two_eq_hermiteVal_of_pair_gt d m (fun S hS => ?_)
      have hle : S.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ S
      simp at hle
      omega
    have hpos : ∀ m : ℕ, 0 < hermiteVal d m := by
      intro m
      unfold hermiteVal
      rw [activeDegSum_eq_sum_ite, Fin.sum_univ_one]
      have hd0 : 1 ≤ d 0 := hd 0
      split_ifs with hm
      · omega
      · simp
    unfold expected
    rw [if_pos]
    · rw [hcoeff j]
      have hj := hpos j
      omega
    · intro k _
      rw [hcoeff k]
      exact hpos k
  · have hr2 : 2 ≤ r := by omega
    have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rcases Finset.exists_min_image Finset.univ d huniv_ne with ⟨i₁, _, hmin₁⟩
    have herase_ne : (Finset.univ.erase i₁).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.exists_min_image (Finset.univ.erase i₁) d herase_ne with ⟨i₂, hi₂_mem, hmin₂⟩
    have hi21 : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂_mem).1
    have hi12 : i₁ ≠ i₂ := hi21.symm
    have hd_min₁ : ∀ k : Fin r, d i₁ ≤ d k := fun k => hmin₁ k (Finset.mem_univ k)
    have hd_min₂ : ∀ k : Fin r, k ≠ i₁ → d i₂ ≤ d k :=
      fun k hk => hmin₂ k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    let j₀ : ℕ := d i₁ + d i₂ - 1
    have hdi1 : 1 ≤ d i₁ := hd i₁
    have hdi2 : 1 ≤ d i₂ := hd i₂
    have hcoeff_le : ∀ m : ℕ, m ≤ j₀ → coeffE 2 d m = hermiteVal d m := by
      intro m hm
      refine coeffE_two_eq_hermiteVal_of_pair_gt d m (fun S hS => ?_)
      have hgt1 : 1 < S.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
      have hsub : ({a, b} : Finset (Fin r)) ⊆ S := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu2
        · exact ha
        · rwa [Finset.mem_singleton.mp hu2]
      have hpair_le : ∑ x ∈ ({a, b} : Finset (Fin r)), d x ≤ ∑ x ∈ S, d x :=
        Finset.sum_le_sum_of_subset hsub
      rw [Finset.sum_pair hab] at hpair_le
      have hab_bound : d i₁ + d i₂ ≤ d a + d b := by
        by_cases ha1 : a = i₁
        · subst ha1
          have hb1 : b ≠ a := hab.symm
          have h2 := hd_min₂ b hb1
          omega
        · have h2 := hd_min₂ a ha1
          have h1 := hd_min₁ b
          omega
      omega
    have hherm_nonpos : ∀ m : ℕ, j₀ ≤ m → hermiteVal d m ≤ 0 := by
      intro m hm
      have hsub : ({i₁, i₂} : Finset (Fin r)) ⊆ Finset.univ.filter (fun i => d i ≤ m) := by
        intro u hu
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ u, ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hu2
        · omega
        · rw [Finset.mem_singleton.mp hu2]
          omega
      have hsum_le :
          ∑ u ∈ ({i₁, i₂} : Finset (Fin r)), (m + 1 - d u) ≤ activeDegSum d m :=
        Finset.sum_le_sum_of_subset hsub
      rw [Finset.sum_pair hi12] at hsum_le
      unfold hermiteVal
      omega
    by_cases hj : j < j₀
    · have hall_eq : (∀ k ≤ j, 0 < coeffE 2 d k) ↔ 0 < hermiteVal d j := by
        have hcongr : (∀ k ≤ j, 0 < coeffE 2 d k) ↔ (∀ k ≤ j, 0 < hermiteVal d k) := by
          refine ⟨fun h k hk => ?_, fun h k hk => ?_⟩
          · rw [← hcoeff_le k (by omega)]
            exact h k hk
          · rw [hcoeff_le k (by omega)]
            exact h k hk
        exact hcongr.trans (forall_le_hermiteVal_pos_iff hd_min₁ j)
      unfold expected
      by_cases hpos : 0 < hermiteVal d j
      · rw [if_pos (hall_eq.mpr hpos), hcoeff_le j (by omega)]
        omega
      · rw [if_neg (fun h => hpos (hall_eq.mp h))]
        omega
    · have hj_ge : j₀ ≤ j := by omega
      have hcj0 : coeffE 2 d j₀ ≤ 0 := by
        rw [hcoeff_le j₀ le_rfl]
        exact hherm_nonpos j₀ le_rfl
      have hnot : ¬ (∀ k ≤ j, 0 < coeffE 2 d k) := by
        intro hall
        have := hall j₀ hj_ge
        omega
      unfold expected
      rw [if_neg hnot]
      have hnonpos := hherm_nonpos j hj_ge
      omega

/-! ### Part 2: Power-linear forms and bivariate monomial utilities -/

/-- Bivariate exponent `a e₀ + b e₁` in `Fin 2 →₀ ℕ`. -/
private noncomputable def biExp (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma biExp_apply_zero (a b : ℕ) : biExp a b 0 = a := by
  simp [biExp]

private lemma biExp_apply_one (a b : ℕ) : biExp a b 1 = b := by
  simp [biExp]

private lemma eq_biExp (s : Fin 2 →₀ ℕ) : s = biExp (s 0) (s 1) := by
  ext x
  fin_cases x <;> simp [biExp]

private lemma biExp_degree (a b : ℕ) : (biExp a b).degree = a + b := by
  rw [biExp, map_add, Finsupp.degree_single, Finsupp.degree_single]

private lemma biExp_inj {a₁ b₁ a₂ b₂ : ℕ} :
    biExp a₁ b₁ = biExp a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨ha, hb⟩ => by rw [ha, hb]⟩
  · simpa [biExp_apply_zero] using congrArg (fun s : Fin 2 →₀ ℕ => s 0) h
  · simpa [biExp_apply_one] using congrArg (fun s : Fin 2 →₀ ℕ => s 1) h

private lemma X_pow_mul_X_pow_eq_monomial (a b : ℕ) :
    (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ a * X 1 ^ b = monomial (biExp a b) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
  rfl

private lemma monomial_eq_smul_X_pow (s : Fin 2 →₀ ℕ) (c : ℂ) :
    monomial s c = c • (X (0 : Fin 2) ^ (s 0) * X 1 ^ (s 1)) := by
  conv_lhs => rw [eq_biExp s]
  rw [Algebra.smul_def, algebraMap_eq, X_pow_mul_X_pow_eq_monomial, C_mul_monomial, mul_one]

/-- Linear form `X 0 + C (i.1 : ℂ) * X 1` associated with index `i : Fin r`. -/
private noncomputable def linForm {r : ℕ} (i : Fin r) : MvPolynomial (Fin 2) ℂ :=
  X 0 + C (i.1 : ℂ) * X 1

/-- Explicit power-linear forms `f i = (X 0 + C (i.1 : ℂ) * X 1) ^ (d i)`. -/
private noncomputable def powerLinearForms {r : ℕ} (d : Fin r → ℕ) :
    Fin r → MvPolynomial (Fin 2) ℂ :=
  fun i => (linForm i) ^ (d i)

private lemma linForm_isHomogeneous {r : ℕ} (i : Fin r) : (linForm i).IsHomogeneous 1 :=
  (isHomogeneous_X ℂ (0 : Fin 2)).add (isHomogeneous_C_mul_X (i.1 : ℂ) (1 : Fin 2))

private lemma powerLinearForms_isHomogeneous {r : ℕ} (d : Fin r → ℕ) (i : Fin r) :
    (powerLinearForms d i).IsHomogeneous (d i) := by
  simpa [powerLinearForms] using (linForm_isHomogeneous i).pow (d i)

/-- Degree-`j` shifted power-linear generator `X 1 ^ m * (X 0 + C (i.1 : ℂ) * X 1) ^ (j - m)`. -/
private noncomputable def genPoly {r : ℕ} (j : ℕ) (i : Fin r) (m : ℕ) : MvPolynomial (Fin 2) ℂ :=
  X 1 ^ m * (linForm i) ^ (j - m)

private lemma genPoly_isHomogeneous {r : ℕ} (j : ℕ) (i : Fin r) {m : ℕ} (hm : m ≤ j) :
    (genPoly j i m).IsHomogeneous j := by
  unfold genPoly
  have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ m |>.IsHomogeneous m :=
    isHomogeneous_X_pow (1 : Fin 2) m
  have h2 : ((linForm i) ^ (j - m)).IsHomogeneous (j - m) := by
    simpa using (linForm_isHomogeneous i).pow (j - m)
  have hadd : m + (j - m) = j := by omega
  simpa [hadd] using h1.mul h2

private lemma genPoly_mem_ideal {r : ℕ} {d : Fin r → ℕ} {j : ℕ} {i : Fin r} {m : ℕ}
    (hdi : d i ≤ j) (hm : m ≤ j - d i) :
    genPoly j i m ∈ Ideal.span (Set.range (powerLinearForms d)) := by
  have hexp : j - m = (j - d i - m) + d i := by omega
  have hmul : genPoly j i m = (X 1 ^ m * linForm i ^ (j - d i - m)) * powerLinearForms d i := by
    unfold genPoly powerLinearForms
    rw [hexp, pow_add, mul_assoc]
  rw [hmul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private lemma coeff_genPoly {r : ℕ} (j : ℕ) (i : Fin r) {m k : ℕ} (hm : m ≤ j) (hk : k ≤ j) :
    coeff (biExp (j - k) k) (genPoly j i m) =
      if m ≤ k then ((j - m).choose (k - m) : ℂ) * (i.1 : ℂ) ^ (k - m) else 0 := by
  unfold genPoly linForm
  rw [add_comm (X (0 : Fin 2)),
    (Commute.all (C (i.1 : ℂ) * X (1 : Fin 2)) (X 0)).add_pow (j - m), Finset.mul_sum, coeff_sum]
  have hterm :
      ∀ u : ℕ,
        X (1 : Fin 2) ^ m *
            ((C (i.1 : ℂ) * X 1) ^ u * X 0 ^ (j - m - u) * ((j - m).choose u : MvPolynomial (Fin 2) ℂ)) =
          monomial (biExp (j - m - u) (m + u)) (((j - m).choose u : ℂ) * (i.1 : ℂ) ^ u) := by
    intro u
    rw [mul_pow, ← C_pow, ← map_natCast C]
    have hring :
        X (1 : Fin 2) ^ m * (C ((i.1 : ℂ) ^ u) * X 1 ^ u * X 0 ^ (j - m - u) * C ((j - m).choose u : ℂ)) =
          C (((j - m).choose u : ℂ) * (i.1 : ℂ) ^ u) * (X 0 ^ (j - m - u) * X 1 ^ (m + u)) := by
      rw [pow_add, C_mul]
      ring
    rw [hring, X_pow_mul_X_pow_eq_monomial, C_mul_monomial, mul_one]
  have hsum_eq :
      (∑ u ∈ Finset.range (j - m + 1),
        coeff (biExp (j - k) k)
          (X (1 : Fin 2) ^ m *
            ((C (i.1 : ℂ) * X 1) ^ u * X 0 ^ (j - m - u) *
              ((j - m).choose u : MvPolynomial (Fin 2) ℂ)))) =
      ∑ u ∈ Finset.range (j - m + 1),
        coeff (biExp (j - k) k)
          (monomial (biExp (j - m - u) (m + u)) (((j - m).choose u : ℂ) * (i.1 : ℂ) ^ u)) :=
    Finset.sum_congr rfl (fun u _ => congrArg (coeff (biExp (j - k) k)) (hterm u))
  rw [hsum_eq]
  split_ifs with hmk
  · rw [Finset.sum_eq_single (k - m)]
    · have hsub1 : j - m - (k - m) = j - k := by omega
      have hsub2 : m + (k - m) = k := by omega
      rw [hsub1, hsub2, coeff_monomial, if_pos rfl]
    · intro u _ hne
      rw [coeff_monomial, if_neg]
      intro heq
      have hmu : m + u = k := (biExp_inj.mp heq).2
      exact hne (by omega)
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · refine Finset.sum_eq_zero (fun u _ => ?_)
    rw [coeff_monomial, if_neg]
    intro heq
    have hmu : m + u = k := (biExp_inj.mp heq).2
    omega

private lemma inv_choose_mul_coeff_genPoly {r : ℕ} (j : ℕ) (i : Fin r) {m k : ℕ}
    (hm : m ≤ j) (hk : k ≤ j) :
    ((j.choose k : ℂ)⁻¹ * coeff (biExp (j - k) k) (genPoly j i m)) =
      (j.choose m : ℂ)⁻¹ * ((k.choose m : ℂ) * (i.1 : ℂ) ^ (k - m)) := by
  rw [coeff_genPoly j i hm hk]
  split_ifs with hmk
  · have hjk_ne : (j.choose k : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hk).ne'
    have hjm_ne : (j.choose m : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hm).ne'
    have hcm : (j.choose k : ℂ) * (k.choose m : ℂ) =
        (j.choose m : ℂ) * ((j - m).choose (k - m) : ℂ) := by
      exact_mod_cast Nat.choose_mul hmk
    calc
      (j.choose k : ℂ)⁻¹ * (((j - m).choose (k - m) : ℂ) * (i.1 : ℂ) ^ (k - m))
          = (j.choose m : ℂ)⁻¹ *
              ((j.choose k : ℂ)⁻¹ * ((j.choose m : ℂ) * ((j - m).choose (k - m) : ℂ))) *
              (i.1 : ℂ) ^ (k - m) := by
            field_simp [hjk_ne, hjm_ne]
      _ = (j.choose m : ℂ)⁻¹ * ((j.choose k : ℂ)⁻¹ * ((j.choose k : ℂ) * (k.choose m : ℂ))) *
            (i.1 : ℂ) ^ (k - m) := by
            rw [← hcm]
      _ = (j.choose m : ℂ)⁻¹ * ((k.choose m : ℂ) * (i.1 : ℂ) ^ (k - m)) := by
            field_simp [hjk_ne, hjm_ne]
  · have hlt : k < m := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

/-! ### Part 3: Ambient apolarity pairing and Hasse-derivative evaluation -/

/-- Ambient `ℂ`-linear functional reading degree-`j` coefficients weighted by `(j.choose k)⁻¹`. -/
private noncomputable def apolarRaw (j : ℕ) (H : Polynomial.degreeLT ℂ (j + 1)) :
    MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ where
  toFun p :=
    ∑ k : Fin (j + 1),
      ((j.choose k.1 : ℂ)⁻¹ * coeff (biExp (j - k.1) k.1) p) * H.1.coeff k.1
  map_add' p q := by
    simp only [coeff_add, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring

/-- Restriction of `apolarRaw` to a `ℂ`-linear map `Polynomial.degreeLT ℂ (j + 1) →ₗ[ℂ] Dual ℂ R_j`. -/
private noncomputable def apolarMap (j : ℕ) :
    Polynomial.degreeLT ℂ (j + 1) →ₗ[ℂ] Module.Dual ℂ (homogeneousSubmodule (Fin 2) ℂ j) where
  toFun H := (apolarRaw j H).domRestrict (homogeneousSubmodule (Fin 2) ℂ j)
  map_add' H₁ H₂ := by
    ext p
    simp only [LinearMap.add_apply, LinearMap.domRestrict_apply, apolarRaw, LinearMap.coe_mk,
      AddHom.coe_mk, Submodule.coe_add, Polynomial.coeff_add, mul_add, Finset.sum_add_distrib]
  map_smul' c H := by
    ext p
    simp only [LinearMap.smul_apply, LinearMap.domRestrict_apply, apolarRaw, LinearMap.coe_mk,
      AddHom.coe_mk, Submodule.coe_smul_of_tower, Polynomial.coeff_smul, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring

private lemma apolarMap_apply (j : ℕ) (H : Polynomial.degreeLT ℂ (j + 1))
    (p : homogeneousSubmodule (Fin 2) ℂ j) :
    apolarMap j H p =
      ∑ k : Fin (j + 1),
        ((j.choose k.1 : ℂ)⁻¹ * coeff (biExp (j - k.1) k.1) p.1) * H.1.coeff k.1 :=
  rfl

private lemma apolarMap_injective (j : ℕ) : Function.Injective (apolarMap j) := by
  rw [injective_iff_map_eq_zero]
  intro H hH
  apply Subtype.ext
  rw [Submodule.coe_zero, ← Polynomial.degreeLTEquiv_eq_zero_iff_eq_zero H.2]
  ext k
  have hk_le : k.1 ≤ j := Nat.lt_succ_iff.mp k.2
  have hdeg : (biExp (j - k.1) k.1).degree = j := by
    rw [biExp_degree]
    omega
  let pk : homogeneousSubmodule (Fin 2) ℂ j :=
    ⟨monomial (biExp (j - k.1) k.1) 1,
      (mem_homogeneousSubmodule j _).mpr (isHomogeneous_monomial 1 hdeg)⟩
  have hval : apolarMap j H pk = 0 := by
    rw [hH]
    rfl
  rw [apolarMap_apply] at hval
  dsimp only [pk] at hval
  rw [Finset.sum_eq_single k] at hval
  · rw [coeff_monomial, if_pos rfl, mul_one] at hval
    have hjk_ne : (j.choose k.1 : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hk_le).ne'
    have hinv_ne : (j.choose k.1 : ℂ)⁻¹ ≠ 0 := inv_ne_zero hjk_ne
    exact (mul_eq_zero.mp hval).resolve_left hinv_ne
  · intro k' _ hk'
    rw [coeff_monomial, if_neg]
    · simp
    · intro heq
      apply hk'
      exact Fin.ext (biExp_inj.mp heq).2.symm
  · intro hnot
    exact absurd (Finset.mem_univ k) hnot

private noncomputable def apolarEquiv (j : ℕ)
    (hdim : Module.finrank ℂ (homogeneousSubmodule (Fin 2) ℂ j) = j + 1) :
    Polynomial.degreeLT ℂ (j + 1) ≃ₗ[ℂ] Module.Dual ℂ (homogeneousSubmodule (Fin 2) ℂ j) := by
  have : FiniteDimensional ℂ (homogeneousSubmodule (Fin 2) ℂ j) :=
    FiniteDimensional.of_finrank_pos (by rw [hdim]; omega)
  have hfin_dom : Module.finrank ℂ (Polynomial.degreeLT ℂ (j + 1)) = j + 1 :=
    (Polynomial.degreeLTEquiv ℂ (j + 1)).finrank_eq.trans (Module.finrank_fin_fun ℂ)
  have hfin_cod : Module.finrank ℂ (Module.Dual ℂ (homogeneousSubmodule (Fin 2) ℂ j)) = j + 1 :=
    Subspace.dual_finrank_eq.trans hdim
  have hinj : Function.Injective (apolarMap j) := apolarMap_injective j
  have hrange_top : LinearMap.range (apolarMap j) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, hfin_dom, hfin_cod]
  exact LinearEquiv.ofBijective (apolarMap j) ⟨hinj, LinearMap.range_eq_top.mp hrange_top⟩

private lemma apolarRaw_genPoly {r : ℕ} (j : ℕ) (H : Polynomial.degreeLT ℂ (j + 1))
    (i : Fin r) {m : ℕ} (hm : m ≤ j) :
    apolarRaw j H (genPoly j i m) =
      (j.choose m : ℂ)⁻¹ * (Polynomial.hasseDeriv m H.1).eval (i.1 : ℂ) := by
  dsimp only [apolarRaw, LinearMap.coe_mk, AddHom.coe_mk]
  have hsum_eq :
      (∑ k : Fin (j + 1),
        ((j.choose k.1 : ℂ)⁻¹ * coeff (biExp (j - k.1) k.1) (genPoly j i m)) * H.1.coeff k.1) =
      (j.choose m : ℂ)⁻¹ *
        ∑ k : Fin (j + 1), ((k.1.choose m : ℂ) * H.1.coeff k.1) * (i.1 : ℂ) ^ (k.1 - m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [inv_choose_mul_coeff_genPoly j i hm (Nat.lt_succ_iff.mp k.2)]
    ring
  rw [hsum_eq]
  congr 1
  have hH_sum : (∑ k : Fin (j + 1), Polynomial.monomial k.1 (H.1.coeff k.1)) = H.1 :=
    (H.1.sum_fin (Polynomial.monomial ·) (by simp) (Polynomial.mem_degreeLT.mp H.2)).trans
      (Polynomial.sum_monomial_eq H.1)
  conv_rhs => rw [← hH_sum]
  rw [map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial]

/-! ### Part 4: Vanishing of `apolarRaw` on the ideal generated by `powerLinearForms` -/

private lemma apolarRaw_eq_zero_of_isHomogeneous_ne {j n : ℕ}
    (H : Polynomial.degreeLT ℂ (j + 1)) {q : MvPolynomial (Fin 2) ℂ}
    (hq : q.IsHomogeneous n) (hne : n ≠ j) :
    apolarRaw j H q = 0 := by
  dsimp only [apolarRaw, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  have hk_le : k.1 ≤ j := Nat.lt_succ_iff.mp k.2
  have hdeg_ne : (biExp (j - k.1) k.1).degree ≠ n := by
    rw [biExp_degree]
    omega
  rw [hq.coeff_eq_zero hdeg_ne]
  simp

private lemma apolarRaw_monomial_mul_powerLinear_eq_zero {r : ℕ} {d : Fin r → ℕ} {j : ℕ}
    {H : Polynomial.degreeLT ℂ (j + 1)}
    (hvan : ∀ i : Fin r, d i ≤ j → ∀ m ≤ j - d i, apolarRaw j H (genPoly j i m) = 0)
    (i : Fin r) (a b : ℕ) :
    apolarRaw j H (X 0 ^ a * X 1 ^ b * powerLinearForms d i) = 0 := by
  by_cases hab : a + b + d i = j
  · have hdi_le : d i ≤ j := by omega
    have hx0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) = linForm i + C (-(i.1 : ℂ)) * X 1 := by
      unfold linForm
      rw [map_neg]
      ring
    have hexp :
        X 0 ^ a * X 1 ^ b * powerLinearForms d i =
          ∑ u ∈ Finset.range (a + 1),
            ((-(i.1 : ℂ)) ^ (a - u) * (a.choose u : ℂ)) • genPoly j i (b + (a - u)) := by
      conv_lhs => rw [hx0]
      rw [(Commute.all (linForm i) (C (-(i.1 : ℂ)) * X 1)).add_pow a, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hu_le : u ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hexp_u : u + d i = j - (b + (a - u)) := by omega
      unfold powerLinearForms genPoly
      rw [Algebra.smul_def, algebraMap_eq, mul_pow, ← C_pow, ← map_natCast C, C_mul]
      have hring :
          linForm i ^ u * (C ((-(i.1 : ℂ)) ^ (a - u)) * X 1 ^ (a - u)) * C (a.choose u : ℂ) *
              X 1 ^ b * linForm i ^ d i =
            C ((-(i.1 : ℂ)) ^ (a - u)) * C (a.choose u : ℂ) *
              ((X 1 ^ b * X 1 ^ (a - u)) * (linForm i ^ u * linForm i ^ d i)) := by
        ring
      rw [hring, ← pow_add, ← pow_add, hexp_u]
    rw [hexp, map_sum]
    refine Finset.sum_eq_zero (fun u hu => ?_)
    have hu_le : u ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [map_smul, hvan i hdi_le (b + (a - u)) (by omega), smul_zero]
  · have h0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ a |>.IsHomogeneous a :=
      isHomogeneous_X_pow 0 a
    have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ b |>.IsHomogeneous b :=
      isHomogeneous_X_pow 1 b
    have hhom : (X 0 ^ a * X 1 ^ b * powerLinearForms d i).IsHomogeneous (a + b + d i) :=
      (h0.mul h1).mul (powerLinearForms_isHomogeneous d i)
    exact apolarRaw_eq_zero_of_isHomogeneous_ne H hhom hab

private lemma apolarRaw_ideal_eq_zero {r : ℕ} {d : Fin r → ℕ} {j : ℕ}
    {H : Polynomial.degreeLT ℂ (j + 1)}
    (hvan : ∀ i : Fin r, d i ≤ j → ∀ m ≤ j - d i, apolarRaw j H (genPoly j i m) = 0)
    {q : MvPolynomial (Fin 2) ℂ} (hq : q ∈ Ideal.span (Set.range (powerLinearForms d))) :
    apolarRaw j H q = 0 := by
  classical
  rcases Ideal.mem_span_range_iff_exists_fun.mp hq with ⟨c, rfl⟩
  rw [map_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  conv_lhs => rw [← (c i).support_sum_monomial_coeff]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero (fun s _ => ?_)
  rw [monomial_eq_smul_X_pow, smul_mul_assoc, map_smul,
    apolarRaw_monomial_mul_powerLinear_eq_zero hvan i (s 0) (s 1), smul_zero]

/-! ### Part 5: Univariate Hasse-derivative divisibility and dimension calculation -/

private lemma dvd_pow_X_sub_C_iff_hasseDeriv_eval_eq_zero
    (q : Polynomial ℂ) (α : ℂ) (e : ℕ) :
    (Polynomial.X - Polynomial.C α) ^ e ∣ q ↔
      ∀ m < e, (Polynomial.hasseDeriv m q).eval α = 0 := by
  refine ⟨fun hdvd m hm => ?_, fun hall => ?_⟩
  · rcases hdvd with ⟨g, rfl⟩
    have htaylor :
        Polynomial.taylor α ((Polynomial.X - Polynomial.C α) ^ e * g) =
          Polynomial.X ^ e * Polynomial.taylor α g := by
      rw [Polynomial.taylor_mul, Polynomial.taylor_pow, map_sub, Polynomial.taylor_X,
        Polynomial.taylor_C, add_sub_cancel_right]
    rw [← Polynomial.taylor_coeff, htaylor]
    exact Polynomial.X_pow_dvd_iff.mp (dvd_mul_right (Polynomial.X ^ e) _) m hm
  · have hdvdX : Polynomial.X ^ e ∣ Polynomial.taylor α q := by
      rw [Polynomial.X_pow_dvd_iff]
      intro m hm
      rw [Polynomial.taylor_coeff]
      exact hall m hm
    rcases hdvdX with ⟨g, hg⟩
    refine ⟨Polynomial.taylor (-α) g, ?_⟩
    have hinv : Polynomial.taylor (-α) (Polynomial.taylor α q) = q := by
      rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
    rw [← hinv, hg, Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X,
      Polynomial.C_neg, ← sub_eq_add_neg]

/-- Monic product `∏_{d i ≤ j} (X - C (i.1 : ℂ)) ^ (j + 1 - d i)` cutting out the apolar dual. -/
private noncomputable def targetPoly {r : ℕ} (d : Fin r → ℕ) (j : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.univ.filter (fun i => d i ≤ j),
    (Polynomial.X - Polynomial.C (i.1 : ℂ)) ^ (j + 1 - d i)

private lemma targetPoly_monic {r : ℕ} (d : Fin r → ℕ) (j : ℕ) :
    (targetPoly d j).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C (i.1 : ℂ)).pow _)

private lemma targetPoly_natDegree {r : ℕ} (d : Fin r → ℕ) (j : ℕ) :
    (targetPoly d j).natDegree = activeDegSum d j := by
  let fac : Fin r → Polynomial ℂ :=
    fun i => (Polynomial.X - Polynomial.C (i.1 : ℂ)) ^ (j + 1 - d i)
  let act : Finset (Fin r) := Finset.univ.filter (fun i => d i ≤ j)
  change (∏ i ∈ act, fac i).natDegree = ∑ i ∈ act, (j + 1 - d i)
  rw [Polynomial.natDegree_prod_of_monic (s := act) (f := fac)
    (fun i _ => (Polynomial.monic_X_sub_C (i.1 : ℂ)).pow (j + 1 - d i))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only [fac]
  rw [(Polynomial.monic_X_sub_C (i.1 : ℂ)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

private lemma targetPoly_dvd_iff {r : ℕ} (d : Fin r → ℕ) (j : ℕ) (q : Polynomial ℂ) :
    targetPoly d j ∣ q ↔
      ∀ i : Fin r, d i ≤ j → (Polynomial.X - Polynomial.C (i.1 : ℂ)) ^ (j + 1 - d i) ∣ q := by
  let fac : Fin r → Polynomial ℂ :=
    fun i => (Polynomial.X - Polynomial.C (i.1 : ℂ)) ^ (j + 1 - d i)
  let act : Finset (Fin r) := Finset.univ.filter (fun i => d i ≤ j)
  change (∏ i ∈ act, fac i) ∣ q ↔ ∀ i : Fin r, d i ≤ j → fac i ∣ q
  refine ⟨fun hdvd i hdi => dvd_trans (Finset.dvd_prod_of_mem fac
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)) hdvd, fun hall => ?_⟩
  refine Finset.prod_dvd_of_coprime (t := act) (s := fac) ?_
    (fun i hi => hall i (Finset.mem_filter.mp hi).2)
  intro i₁ _ i₂ _ hne
  dsimp only [Function.onFun, fac]
  have hval_ne : (i₁.1 : ℂ) ≠ (i₂.1 : ℂ) := by
    intro heq
    apply hne
    exact Fin.ext (Nat.cast_injective heq)
  have hunit : IsUnit ((i₁.1 : ℂ) - (i₂.1 : ℂ)) :=
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hval_ne)
  exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub hunit).pow

/-- Exact algebraic computation of `hilbertFn (powerLinearForms d) j` via Hasse-derivative apolarity. -/
private lemma hilbertFn_powerLinear_eq {r : ℕ} (d : Fin r → ℕ)
    (hdim : ∀ j : ℕ, Module.finrank ℂ (homogeneousSubmodule (Fin 2) ℂ j) = j + 1) (j : ℕ) :
    hilbertFn (powerLinearForms d) j = max 0 (hermiteVal d j) := by
  let Rj := homogeneousSubmodule (Fin 2) ℂ j
  let Ij : Submodule ℂ (MvPolynomial (Fin 2) ℂ) :=
    (Ideal.span (Set.range (powerLinearForms d))).restrictScalars ℂ ⊓ Rj
  let W : Submodule ℂ Rj := Ij.comap Rj.subtype
  have : FiniteDimensional ℂ Rj := FiniteDimensional.of_finrank_pos (by rw [hdim j]; omega)
  let eWI : W ≃ₗ[ℂ] Ij :=
    { toFun := fun w => ⟨w.1.1, w.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfin_W : Module.finrank ℂ W = Module.finrank ℂ Ij := eWI.finrank_eq
  have hdual_sum : Module.finrank ℂ W + Module.finrank ℂ W.dualAnnihilator = j + 1 :=
    (Subspace.finrank_add_finrank_dualAnnihilator_eq W).trans (hdim j)
  let Λ := apolarEquiv j (hdim j)
  let K : Submodule ℂ (Polynomial.degreeLT ℂ (j + 1)) := W.dualAnnihilator.comap (apolarMap j)
  let eKW : K ≃ₗ[ℂ] W.dualAnnihilator :=
    { toFun := fun H => ⟨Λ H.1, H.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add Λ _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul Λ c _)
      invFun := fun φ => ⟨Λ.symm φ.1, by
        change Λ (Λ.symm φ.1) ∈ W.dualAnnihilator
        rw [Λ.apply_symm_apply]
        exact φ.2⟩
      left_inv := fun H => Subtype.ext (Λ.symm_apply_apply H.1)
      right_inv := fun φ => Subtype.ext (Λ.apply_symm_apply φ.1) }
  have hfin_K : Module.finrank ℂ K = Module.finrank ℂ W.dualAnnihilator := eKW.finrank_eq
  have hhilb_eq_K : hilbertFn (powerLinearForms d) j = (Module.finrank ℂ K : ℤ) := by
    unfold hilbertFn
    change (Module.finrank ℂ Rj : ℤ) - (Module.finrank ℂ Ij : ℤ) = (Module.finrank ℂ K : ℤ)
    rw [hdim j, ← hfin_W, hfin_K]
    omega
  have hmem_K : ∀ H : Polynomial.degreeLT ℂ (j + 1), H ∈ K ↔ targetPoly d j ∣ H.1 := by
    intro H
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator, targetPoly_dvd_iff]
    refine ⟨fun hK i hdi => ?_, fun hdvd p hpW => ?_⟩
    · rw [dvd_pow_X_sub_C_iff_hasseDeriv_eval_eq_zero]
      intro m hm_lt
      have hm_le_sub : m ≤ j - d i := by omega
      have hm_le_j : m ≤ j := by omega
      let gp : Rj := ⟨genPoly j i m, (mem_homogeneousSubmodule j _).mpr
        (genPoly_isHomogeneous j i hm_le_j)⟩
      have hgpW : gp ∈ W := ⟨genPoly_mem_ideal hdi hm_le_sub, gp.2⟩
      have hz : apolarRaw j H (genPoly j i m) = 0 := hK gp hgpW
      rw [apolarRaw_genPoly j H i hm_le_j] at hz
      have hjm_ne : (j.choose m : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hm_le_j).ne'
      exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hjm_ne)
    · have hvan : ∀ i : Fin r, d i ≤ j → ∀ m ≤ j - d i, apolarRaw j H (genPoly j i m) = 0 := by
        intro i hdi m hm_le_sub
        have hm_lt : m < j + 1 - d i := by omega
        have hm_le_j : m ≤ j := by omega
        have hev : (Polynomial.hasseDeriv m H.1).eval (i.1 : ℂ) = 0 :=
          (dvd_pow_X_sub_C_iff_hasseDeriv_eval_eq_zero H.1 (i.1 : ℂ) (j + 1 - d i)).mp
            (hdvd i hdi) m hm_lt
        rw [apolarRaw_genPoly j H i hm_le_j, hev, mul_zero]
      exact apolarRaw_ideal_eq_zero hvan hpW.1
  let P := targetPoly d j
  let M := activeDegSum d j
  have hP_monic : P.Monic := targetPoly_monic d j
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg : P.natDegree = M := targetPoly_natDegree d j
  rw [hhilb_eq_K]
  by_cases hM : j + 1 ≤ M
  · have hK_bot : K = ⊥ := by
      rw [eq_bot_iff]
      intro H hH
      have hdvd : P ∣ H.1 := (hmem_K H).mp hH
      have hH0 : H.1 = 0 := by
        by_contra hne
        have hlt : H.1.natDegree < j + 1 :=
          (Polynomial.natDegree_lt_iff_degree_lt hne).mpr (Polynomial.mem_degreeLT.mp H.2)
        have hle : M ≤ H.1.natDegree := by
          rw [← hP_deg]
          exact Polynomial.natDegree_le_of_dvd hdvd hne
        omega
      exact Subtype.ext hH0
    rw [hK_bot, finrank_bot]
    unfold hermiteVal
    change (0 : ℤ) = max 0 ((j + 1 : ℤ) - (M : ℤ))
    omega
  · have hM_lt : M < j + 1 := by omega
    have hmul_mem : ∀ Q : Polynomial.degreeLT ℂ (j + 1 - M),
        P * Q.1 ∈ Polynomial.degreeLT ℂ (j + 1) := by
      intro Q
      by_cases hQ0 : Q.1 = 0
      · rw [hQ0, mul_zero]
        exact Submodule.zero_mem _
      · have hPQ_ne : P * Q.1 ≠ 0 := mul_ne_zero hP_ne hQ0
        have hQ_lt : Q.1.natDegree < j + 1 - M :=
          (Polynomial.natDegree_lt_iff_degree_lt hQ0).mpr (Polynomial.mem_degreeLT.mp Q.2)
        have hPQ_lt : (P * Q.1).natDegree < j + 1 := by
          rw [Polynomial.natDegree_mul hP_ne hQ0, hP_deg]
          omega
        exact Polynomial.mem_degreeLT.mpr ((Polynomial.natDegree_lt_iff_degree_lt hPQ_ne).mp hPQ_lt)
    let mulPLin : Polynomial.degreeLT ℂ (j + 1 - M) →ₗ[ℂ] K :=
      { toFun := fun Q => ⟨⟨P * Q.1, hmul_mem Q⟩, (hmem_K _).mpr (dvd_mul_right P Q.1)⟩
        map_add' := fun Q₁ Q₂ => by
          apply Subtype.ext
          apply Subtype.ext
          exact mul_add P Q₁.1 Q₂.1
        map_smul' := fun c Q => by
          apply Subtype.ext
          apply Subtype.ext
          exact mul_smul_comm c P Q.1 }
    have hmul_inj : Function.Injective mulPLin := by
      intro Q₁ Q₂ heq
      have hPQ : P * Q₁.1 = P * Q₂.1 := congrArg (fun x : K => x.1.1) heq
      exact Subtype.ext (mul_left_cancel₀ hP_ne hPQ)
    have hmul_surj : Function.Surjective mulPLin := by
      intro Hk
      rcases (hmem_K Hk.1).mp Hk.2 with ⟨q, hq⟩
      have hq_mem : q ∈ Polynomial.degreeLT ℂ (j + 1 - M) := by
        by_cases hq0 : q = 0
        · rw [hq0]
          exact Submodule.zero_mem _
        · have hH_ne : Hk.1.1 ≠ 0 := by
            rw [hq]
            exact mul_ne_zero hP_ne hq0
          have hH_lt : Hk.1.1.natDegree < j + 1 :=
            (Polynomial.natDegree_lt_iff_degree_lt hH_ne).mpr (Polynomial.mem_degreeLT.mp Hk.1.2)
          have hq_lt : q.natDegree < j + 1 - M := by
            rw [hq, Polynomial.natDegree_mul hP_ne hq0, hP_deg] at hH_lt
            omega
          exact Polynomial.mem_degreeLT.mpr ((Polynomial.natDegree_lt_iff_degree_lt hq0).mp hq_lt)
      refine ⟨⟨q, hq_mem⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact hq.symm
    let eMul : Polynomial.degreeLT ℂ (j + 1 - M) ≃ₗ[ℂ] K :=
      LinearEquiv.ofBijective mulPLin ⟨hmul_inj, hmul_surj⟩
    have hfin_degLT : Module.finrank ℂ (Polynomial.degreeLT ℂ (j + 1 - M)) = j + 1 - M :=
      (Polynomial.degreeLTEquiv ℂ (j + 1 - M)).finrank_eq.trans (Module.finrank_fin_fun ℂ)
    rw [← eMul.finrank_eq, hfin_degLT]
    unfold hermiteVal
    change ((j + 1 - M : ℕ) : ℤ) = max 0 ((j + 1 : ℤ) - (M : ℤ))
    omega

end BivariateFroberg

theorem OMA.solution :
    OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1_H1_R1.H1 := by
  intro r d hr hd hdim _hexp0
  refine ⟨powerLinearForms d, powerLinearForms_isHomogeneous d, fun j => ?_⟩
  rw [hilbertFn_powerLinear_eq d hdim j, expected_two_eq d hr hd j]
