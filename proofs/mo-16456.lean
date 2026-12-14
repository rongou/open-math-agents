import OMAStatements.S_mo_16456

open OMA.S_mo_16456
open scoped BigOperators

namespace OMA.P_mo_16456

-- ============================================================================
-- Section 1: Part 1 & Part 2 — Hermite Derivatives, ODE & Origin Values
-- ============================================================================

private lemma hermitePoly_hasDerivAt_aux (m : ℕ) :
    (∀ x : ℝ, HasDerivAt (hermitePoly (m + 1)) (2 * ((m + 1 : ℕ) : ℝ) * hermitePoly m x) x) ∧
    (∀ x : ℝ, HasDerivAt (hermitePoly (m + 2)) (2 * ((m + 2 : ℕ) : ℝ) * hermitePoly (m + 1) x) x) := by
  induction m with
  | zero =>
    constructor
    · intro x
      have hfun : hermitePoly 1 = fun y => 2 * y := by funext y; rfl
      rw [hfun]
      simpa [hermitePoly] using (hasDerivAt_id x).const_mul (2 : ℝ)
    · intro x
      have hfun : hermitePoly 2 = fun y => 2 * y * (2 * y) - 2 * ((1 : ℕ) : ℝ) * 1 := by
        funext y; rfl
      rw [hfun]
      have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h2 := (h1.fun_mul h1).fun_sub (hasDerivAt_const x (2 * ((1 : ℕ) : ℝ) * 1))
      have hd : 2 * (2 * x) + 2 * x * 2 - 0 = 2 * ((2 : ℕ) : ℝ) * hermitePoly 1 x := by
        simp only [hermitePoly]; push_cast; ring
      rwa [hd] at h2
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    intro x
    have hfun : hermitePoly (m + 3) = fun y =>
        2 * y * hermitePoly (m + 2) y - 2 * ((m + 2 : ℕ) : ℝ) * hermitePoly (m + 1) y := by
      funext y; rfl
    rw [hfun]
    have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hmul := h1.fun_mul (ih.2 x)
    have hsub := hmul.fun_sub ((ih.1 x).const_mul (2 * ((m + 2 : ℕ) : ℝ)))
    have hd :
        2 * hermitePoly (m + 2) x +
          2 * x * (2 * ((m + 2 : ℕ) : ℝ) * hermitePoly (m + 1) x) -
          2 * ((m + 2 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) * hermitePoly m x) =
        2 * ((m + 3 : ℕ) : ℝ) * hermitePoly (m + 2) x := by
      have hrec : hermitePoly (m + 2) x =
          2 * x * hermitePoly (m + 1) x - 2 * ((m + 1 : ℕ) : ℝ) * hermitePoly m x := rfl
      rw [hrec]
      push_cast
      ring
    rwa [hd] at hsub

private theorem part1_hermite_deriv_ode (m : ℕ) (x : ℝ) :
    HasDerivAt (hermitePoly (m + 1)) (2 * ((m + 1 : ℕ) : ℝ) * hermitePoly m x) x ∧
    4 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * hermitePoly m x -
      2 * x * (2 * ((m + 2 : ℕ) : ℝ) * hermitePoly (m + 1) x) +
      2 * ((m + 2 : ℕ) : ℝ) * hermitePoly (m + 2) x = 0 := by
  refine ⟨(hermitePoly_hasDerivAt_aux m).1 x, ?_⟩
  have hrec : hermitePoly (m + 2) x =
      2 * x * hermitePoly (m + 1) x - 2 * ((m + 1 : ℕ) : ℝ) * hermitePoly m x := rfl
  rw [hrec]
  ring

private theorem part2_hermite_origin (k : ℕ) :
    hermitePoly (2 * k + 1) 0 = 0 ∧
    hermitePoly (2 * k) 0 =
      (-1 : ℝ) ^ k * ((Nat.factorial (2 * k) : ℝ) / (Nat.factorial k : ℝ)) := by
  induction k with
  | zero =>
    simp [hermitePoly]
  | succ k ih =>
    have hodd : hermitePoly (2 * (k + 1) + 1) 0 = 0 := by
      have hrec : hermitePoly (2 * (k + 1) + 1) 0 =
          2 * 0 * hermitePoly (2 * k + 2) 0 -
            2 * ((2 * k + 2 : ℕ) : ℝ) * hermitePoly (2 * k + 1) 0 := rfl
      rw [hrec, ih.1]
      ring
    have heven : hermitePoly (2 * (k + 1)) 0 =
        (-1 : ℝ) ^ (k + 1) * ((Nat.factorial (2 * (k + 1)) : ℝ) / (Nat.factorial (k + 1) : ℝ)) := by
      have hrec : hermitePoly (2 * (k + 1)) 0 =
          2 * 0 * hermitePoly (2 * k + 1) 0 -
            2 * ((2 * k + 1 : ℕ) : ℝ) * hermitePoly (2 * k) 0 := rfl
      rw [hrec, ih.2]
      have hfac1 : (Nat.factorial (2 * (k + 1)) : ℝ) =
          ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
        have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h1, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have hfac2 : (Nat.factorial (k + 1) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hne1 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hne2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [hfac1, hfac2, pow_succ]
      push_cast
      field_simp [hne1, hne2]
      ring
    exact ⟨hodd, heven⟩

-- ============================================================================
-- Section 2: Part 3 — Inverse Weierstrass Generating Function & Dirichlet Term
-- ============================================================================

private noncomputable def hermiteCoeff (m k : ℕ) : ℝ :=
  if (m - k) % 2 = 0 then
    (Nat.factorial m : ℝ) * (-1 : ℝ) ^ ((m - k) / 2) /
      ((Nat.factorial k : ℝ) * (Nat.factorial ((m - k) / 2) : ℝ))
  else 0

private lemma hermitePoly_explicit (m : ℕ) (x : ℝ) :
    hermitePoly m x = ∑ k ∈ Finset.range (m + 1), hermiteCoeff m k * (2 * x) ^ k := by
  have hpair : ∀ n : ℕ,
      (hermitePoly n x = ∑ k ∈ Finset.range (n + 1), hermiteCoeff n k * (2 * x) ^ k) ∧
      (hermitePoly (n + 1) x =
        ∑ k ∈ Finset.range (n + 2), hermiteCoeff (n + 1) k * (2 * x) ^ k) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [hermitePoly, hermiteCoeff]
      · simp [hermitePoly, hermiteCoeff, Finset.sum_range_succ]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : hermitePoly (n + 2) x =
          2 * x * hermitePoly (n + 1) x - 2 * ((n + 1 : ℕ) : ℝ) * hermitePoly n x := rfl
      rw [hrec, ih.1, ih.2]
      rw [Finset.mul_sum, Finset.mul_sum]
      have hshift :
          ∑ k ∈ Finset.range (n + 2), 2 * x * (hermiteCoeff (n + 1) k * (2 * x) ^ k) =
            ∑ k ∈ Finset.range (n + 3),
              (if k = 0 then 0 else hermiteCoeff (n + 1) (k - 1)) * (2 * x) ^ k := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [pow_succ']
        ring
      have hpad :
          ∑ k ∈ Finset.range (n + 1),
            2 * ((n + 1 : ℕ) : ℝ) * (hermiteCoeff n k * (2 * x) ^ k) =
            ∑ k ∈ Finset.range (n + 3),
              (if k ≤ n then 2 * ((n + 1 : ℕ) : ℝ) * hermiteCoeff n k else 0) * (2 * x) ^ k := by
        conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 : ¬(n + 2 ≤ n) := by omega
        have h2 : ¬(n + 1 ≤ n) := by omega
        simp only [h1, h2, ↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [hle, ↓reduceIte]
        ring
      rw [hshift, hpad, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkle : k ≤ n + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← sub_mul]
      congr 1
      by_cases hpar : (n + 2 - k) % 2 = 0
      · have hk0_or : k = 0 ∨ 1 ≤ k := by omega
        rcases hk0_or with rfl | hk1
        · have hle : 0 ≤ n := Nat.zero_le n
          have hpar0 : (n - 0) % 2 = 0 := by omega
          simp only [↓reduceIte, hle, zero_sub, hermiteCoeff, hpar, hpar0]
          set j := n / 2
          have hdiv1 : (n + 2 - 0) / 2 = j + 1 := by omega
          have hdiv2 : (n - 0) / 2 = j := by omega
          rw [hdiv1, hdiv2]
          have hfac_n2 : (Nat.factorial (n + 1 + 1) : ℝ) =
              ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
            rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
          have hfac_j1 : (Nat.factorial (j + 1) : ℝ) =
              ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hne_j : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hne_j1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
          have hn2_eq : ((n + 2 : ℕ) : ℝ) = 2 * ((j + 1 : ℕ) : ℝ) := by
            exact_mod_cast show n + 2 = 2 * (j + 1) by omega
          rw [hfac_n2, hfac_j1, hn2_eq, pow_succ]
          simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
          field_simp [hne_j, hne_j1]
        · by_cases hkn : k ≤ n
          · have hpar1 : (n + 1 - (k - 1)) % 2 = 0 := by omega
            have hpar2 : (n - k) % 2 = 0 := by omega
            have hk_ne : k ≠ 0 := by omega
            simp only [hk_ne, hkn, ↓reduceIte, hermiteCoeff, hpar, hpar1, hpar2]
            set j := (n - k) / 2
            have hdiv0 : (n + 2 - k) / 2 = j + 1 := by omega
            have hdiv1 : (n + 1 - (k - 1)) / 2 = j + 1 := by omega
            rw [hdiv0, hdiv1]
            have hfac_n2 : (Nat.factorial (n + 1 + 1) : ℝ) =
                ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
              rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
            have hfac_n1 : (Nat.factorial (n + 1) : ℝ) =
                ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
              rw [Nat.factorial_succ]; push_cast; ring
            have hfac_k : (Nat.factorial k : ℝ) =
                (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
              have hks : k = (k - 1) + 1 := by omega
              conv_lhs => rw [hks, Nat.factorial_succ]
              push_cast
              have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
                exact_mod_cast show (k - 1) + 1 = k by omega
              rw [this]
            have hfac_j1 : (Nat.factorial (j + 1) : ℝ) =
                ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
              rw [Nat.factorial_succ]; push_cast; ring
            have hne_k1 : (Nat.factorial (k - 1) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
            have hne_k : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
            have hne_j : (Nat.factorial j : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
            have hne_j1 : ((j + 1 : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
            have hsum_eq : (k : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
              exact_mod_cast show k + 2 * (j + 1) = n + 2 by omega
            rw [hfac_n2, hfac_n1, hfac_k, hfac_j1, pow_succ]
            field_simp [hne_k1, hne_k, hne_j, hne_j1]
            nlinarith [hsum_eq]
          · have hk_eq : k = n + 2 := by omega
            subst hk_eq
            have hne : n + 2 ≠ 0 := by omega
            have hnotle : ¬(n + 2 ≤ n) := by omega
            simp only [hne, hnotle, ↓reduceIte, sub_zero, hermiteCoeff]
            have h1 : n + 2 - (n + 2) = 0 := by omega
            have h2 : n + 1 - (n + 2 - 1) = 0 := by omega
            rw [h1, h2]
            simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, pow_zero, mul_one,
              Nat.factorial_zero, Nat.cast_one]
            have hne1 : (Nat.factorial (n + 2) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 2))
            have hne2 : (Nat.factorial (n + 1) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
            have hsub_eq : n + 2 - 1 = n + 1 := by omega
            rw [hsub_eq]
            field_simp [hne1, hne2]
      · have hpar1 : k ≠ 0 → (n + 1 - (k - 1)) % 2 ≠ 0 := by intro hk; omega
        have hpar2 : k ≤ n → (n - k) % 2 ≠ 0 := by intro hle; omega
        by_cases hk0 : k = 0
        · subst hk0
          have hle : 0 ≤ n := Nat.zero_le n
          simp only [↓reduceIte, hle, hermiteCoeff, hpar, hpar2 hle, mul_zero, sub_self]
        · by_cases hle : k ≤ n
          · simp only [hk0, hle, ↓reduceIte, hermiteCoeff, hpar, hpar1 hk0, hpar2 hle,
              mul_zero, sub_self]
          · simp only [hk0, hle, ↓reduceIte, hermiteCoeff, hpar, hpar1 hk0, sub_self]
  exact (hpair m).1

private lemma hasSum_even_pad {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (S : E)
    (hf : HasSum f S) :
    HasSum (fun n : ℕ => if n % 2 = 0 then f (n / 2) else 0) S := by
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
    intro a b h
    dsimp only at h
    omega
  rw [← hinj.hasSum_iff]
  · have heq : (fun k : ℕ => if (2 * k) % 2 = 0 then f ((2 * k) / 2) else 0) = f := by
      funext k
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : (2 * k) / 2 = k := by omega
      simp [h1, h2]
    simpa only [Function.comp_def, heq] using hf
  · intro n hn
    have hodd : n % 2 ≠ 0 := by
      intro hev
      refine hn ⟨n / 2, ?_⟩
      dsimp only
      omega
    simp [hodd]

private lemma summable_norm_even_pad {E : Type*} [NormedAddCommGroup E] (f : ℕ → E)
    (hf : Summable (fun k => ‖f k‖)) :
    Summable (fun n : ℕ => ‖if n % 2 = 0 then f (n / 2) else 0‖) := by
  obtain ⟨S, hS⟩ := hf
  have hpad := hasSum_even_pad (fun k => ‖f k‖) S hS
  have heq : (fun n : ℕ => ‖if n % 2 = 0 then f (n / 2) else 0‖) =
      (fun n : ℕ => if n % 2 = 0 then ‖f (n / 2)‖ else 0) := by
    funext n
    split_ifs <;> simp
  rw [heq]
  exact ⟨S, hpad⟩

private lemma complex_exp_hasSum (w : ℂ) :
    HasSum (fun k : ℕ => w ^ k / (Nat.factorial k : ℂ)) (Complex.exp w) := by
  rw [Complex.exp_eq_exp_ℂ]
  simpa [div_eq_mul_inv, mul_comm] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) w

private lemma real_exp_hasSum (y : ℝ) :
    HasSum (fun k : ℕ => y ^ k / (Nat.factorial k : ℝ)) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa [div_eq_mul_inv, mul_comm] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y

private lemma hasSum_cauchy_product_range (a b : ℕ → ℂ) (A B : ℂ)
    (ha : HasSum a A) (hb : HasSum b B)
    (ha_norm : Summable (fun k => ‖a k‖)) (hb_norm : Summable (fun k => ‖b k‖)) :
    HasSum (fun m : ℕ => ∑ k ∈ Finset.range (m + 1), a k * b (m - k)) (A * B) := by
  let c : ℕ → ℂ := fun m => ∑ k ∈ Finset.range (m + 1), a k * b (m - k)
  let SA : ℝ := ∑' k : ℕ, ‖a k‖
  let SB : ℝ := ∑' j : ℕ, ‖b j‖
  have hSA_ge : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖a k‖ ≤ SA :=
    fun N => ha_norm.sum_le_tsum (Finset.range N) (fun _ _ => norm_nonneg _)
  have hSB_ge : ∀ N : ℕ, ∑ j ∈ Finset.range N, ‖b j‖ ≤ SB :=
    fun N => hb_norm.sum_le_tsum (Finset.range N) (fun _ _ => norm_nonneg _)
  have hSA_nn : 0 ≤ SA := tsum_nonneg (fun _ => norm_nonneg _)
  have hSB_nn : 0 ≤ SB := tsum_nonneg (fun _ => norm_nonneg _)
  have htri_eq : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1), a k * b (m - k) =
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
          a p.1 * b p.2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hset :
          (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 + p.2 < N + 1) =
            (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N) ∪
            (Finset.range (N + 1)).image (fun k => (k, N - k)) := by
        ext ⟨k, j⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hk, hj⟩, hkj⟩
          by_cases hlt : k + j < N
          · exact Or.inl ⟨⟨by omega, by omega⟩, hlt⟩
          · exact Or.inr ⟨k, by omega, rfl, by omega⟩
        · rintro (⟨⟨hk, hj⟩, hkj⟩ | ⟨k', hk', rfl, rfl⟩)
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hdisj :
          Disjoint ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N))
            ((Finset.range (N + 1)).image (fun k => (k, N - k))) := by
        rw [Finset.disjoint_left]
        intro ⟨k, j⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
          Prod.mk.injEq] at h1 h2
        rcases h2 with ⟨k', hk', rfl, rfl⟩
        omega
      rw [hset, Finset.sum_union hdisj, Finset.sum_image]
      intro k1 _ k2 _ heq
      exact (Prod.mk.inj heq).1
  have htri_norm : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, ‖c m‖ ≤ SA * SB := by
    intro N
    have h1 :
        ∑ m ∈ Finset.range N, ‖c m‖ ≤
          ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1), ‖a k‖ * ‖b (m - k)‖ := by
      refine Finset.sum_le_sum (fun m _ => ?_)
      calc
        ‖∑ k ∈ Finset.range (m + 1), a k * b (m - k)‖
            ≤ ∑ k ∈ Finset.range (m + 1), ‖a k * b (m - k)‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (m + 1), ‖a k‖ * ‖b (m - k)‖ := by simp_rw [norm_mul]
    have htri_real :
        ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1), ‖a k‖ * ‖b (m - k)‖ =
          ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
            ‖a p.1‖ * ‖b p.2‖ := by
      clear h1
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hset :
            (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 + p.2 < N + 1) =
              (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N) ∪
              (Finset.range (N + 1)).image (fun k => (k, N - k)) := by
          ext ⟨k, j⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hk, hj⟩, hkj⟩
            by_cases hlt : k + j < N
            · exact Or.inl ⟨⟨by omega, by omega⟩, hlt⟩
            · exact Or.inr ⟨k, by omega, rfl, by omega⟩
          · rintro (⟨⟨hk, hj⟩, hkj⟩ | ⟨k', hk', rfl, rfl⟩)
            · exact ⟨⟨by omega, by omega⟩, by omega⟩
            · exact ⟨⟨by omega, by omega⟩, by omega⟩
        have hdisj :
            Disjoint ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N))
              ((Finset.range (N + 1)).image (fun k => (k, N - k))) := by
          rw [Finset.disjoint_left]
          intro ⟨k, j⟩ h1 h2
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
            Prod.mk.injEq] at h1 h2
          rcases h2 with ⟨k', hk', rfl, rfl⟩
          omega
        rw [hset, Finset.sum_union hdisj, Finset.sum_image]
        intro k1 _ k2 _ heq
        exact (Prod.mk.inj heq).1
    have hsub :
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
          ‖a p.1‖ * ‖b p.2‖ ≤
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖a p.1‖ * ‖b p.2‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hprod_eq :
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖a p.1‖ * ‖b p.2‖ =
          (∑ k ∈ Finset.range N, ‖a k‖) * (∑ j ∈ Finset.range N, ‖b j‖) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm)
    calc
      ∑ m ∈ Finset.range N, ‖c m‖
          ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖a p.1‖ * ‖b p.2‖ := by
        linarith [h1, htri_real, hsub]
      _ = (∑ k ∈ Finset.range N, ‖a k‖) * (∑ j ∈ Finset.range N, ‖b j‖) := hprod_eq
      _ ≤ SA * SB := mul_le_mul (hSA_ge N) (hSB_ge N)
          (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hSA_nn
  have hc_summable : Summable (fun m => ‖c m‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) htri_norm
  rw [hasSum_iff_tendsto_nat_of_summable_norm hc_summable]
  have hprod_tend :
      Filter.Tendsto
        (fun N : ℕ => (∑ k ∈ Finset.range N, a k) * (∑ j ∈ Finset.range N, b j))
        Filter.atTop (nhds (A * B)) :=
    ha.tendsto_sum_nat.mul hb.tendsto_sum_nat
  have hdiff_zero :
      Filter.Tendsto
        (fun N : ℕ =>
          (∑ k ∈ Finset.range N, a k) * (∑ j ∈ Finset.range N, b j) -
            ∑ m ∈ Finset.range N, c m)
        Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro eps heps
    have hA_tail :
        Filter.Tendsto (fun M : ℕ => SA - ∑ k ∈ Finset.range M, ‖a k‖) Filter.atTop (nhds 0) := by
      simpa only [SA, sub_self] using (tendsto_const_nhds (x := SA)).sub ha_norm.hasSum.tendsto_sum_nat
    have hB_tail :
        Filter.Tendsto (fun M : ℕ => SB - ∑ j ∈ Finset.range M, ‖b j‖) Filter.atTop (nhds 0) := by
      simpa only [SB, sub_self] using (tendsto_const_nhds (x := SB)).sub hb_norm.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at hA_tail hB_tail
    obtain ⟨NA, hNA⟩ := hA_tail (eps / (2 * (SB + 1))) (by positivity)
    obtain ⟨NB, hNB⟩ := hB_tail (eps / (2 * (SA + 1))) (by positivity)
    refine ⟨2 * max NA NB + 2, fun N hN => ?_⟩
    rw [dist_zero_right]
    have hsq_eq :
        (∑ k ∈ Finset.range N, a k) * (∑ j ∈ Finset.range N, b j) =
          ∑ p ∈ Finset.range N ×ˢ Finset.range N, a p.1 * b p.2 := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => by dsimp only; exact Finset.mul_sum _ _ _)
    have hdiff_eq :
        (∑ k ∈ Finset.range N, a k) * (∑ j ∈ Finset.range N, b j) -
          ∑ m ∈ Finset.range N, c m =
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬(p.1 + p.2 < N)),
          a p.1 * b p.2 := by
      rw [hsq_eq, htri_eq N,
        ← Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N)
          (fun p => p.1 + p.2 < N) (fun p => a p.1 * b p.2)]
      ring
    rw [hdiff_eq]
    let M : ℕ := N / 2
    have hsub_union :
        (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬(p.1 + p.2 < N)) ⊆
          (Finset.Ico M N ×ˢ Finset.range N) ∪ (Finset.range N ×ˢ Finset.Ico M N) := by
      intro ⟨k, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_Ico] at hp ⊢
      by_cases hk : M ≤ k
      · exact Or.inl ⟨⟨hk, hp.1.1⟩, hp.1.2⟩
      · exact Or.inr ⟨hp.1.1, ⟨by omega, hp.1.2⟩⟩
    have hnorm_le :
        ‖∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬(p.1 + p.2 < N)),
            a p.1 * b p.2‖ ≤
          (∑ k ∈ Finset.Ico M N, ‖a k‖) * SB + SA * (∑ j ∈ Finset.Ico M N, ‖b j‖) := by
      calc
        ‖∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬(p.1 + p.2 < N)),
            a p.1 * b p.2‖
            ≤ ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬(p.1 + p.2 < N)),
                ‖a p.1‖ * ‖b p.2‖ := by
          calc
            _ ≤ ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬(p.1 + p.2 < N)),
                  ‖a p.1 * b p.2‖ := norm_sum_le _ _
            _ = _ := by simp_rw [norm_mul]
        _ ≤ ∑ p ∈ (Finset.Ico M N ×ˢ Finset.range N) ∪ (Finset.range N ×ˢ Finset.Ico M N),
              ‖a p.1‖ * ‖b p.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_union
            (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ (∑ p ∈ Finset.Ico M N ×ˢ Finset.range N, ‖a p.1‖ * ‖b p.2‖) +
            (∑ p ∈ Finset.range N ×ˢ Finset.Ico M N, ‖a p.1‖ * ‖b p.2‖) := by
          have hui := Finset.sum_union_inter (s₁ := Finset.Ico M N ×ˢ Finset.range N)
            (s₂ := Finset.range N ×ˢ Finset.Ico M N) (f := fun p : ℕ × ℕ => ‖a p.1‖ * ‖b p.2‖)
          have hnn : 0 ≤ ∑ p ∈ (Finset.Ico M N ×ˢ Finset.range N) ∩ (Finset.range N ×ˢ Finset.Ico M N),
              ‖a p.1‖ * ‖b p.2‖ :=
            Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
          linarith
        _ = (∑ k ∈ Finset.Ico M N, ‖a k‖) * (∑ j ∈ Finset.range N, ‖b j‖) +
            (∑ k ∈ Finset.range N, ‖a k‖) * (∑ j ∈ Finset.Ico M N, ‖b j‖) := by
          rw [Finset.sum_product, Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
          congr 1 <;> refine Finset.sum_congr rfl (fun k _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm)
        _ ≤ (∑ k ∈ Finset.Ico M N, ‖a k‖) * SB + SA * (∑ j ∈ Finset.Ico M N, ‖b j‖) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (hSB_ge N)
              (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
          · exact mul_le_mul_of_nonneg_right (hSA_ge N)
              (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    have hM_le : M ≤ N := Nat.div_le_self N 2
    have hico_A : ∑ k ∈ Finset.Ico M N, ‖a k‖ ≤ SA - ∑ k ∈ Finset.range M, ‖a k‖ := by
      have hsplit : Finset.range N = Finset.range M ∪ Finset.Ico M N := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range M) (Finset.Ico M N) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have hsum : ∑ k ∈ Finset.range M, ‖a k‖ + ∑ k ∈ Finset.Ico M N, ‖a k‖ =
          ∑ k ∈ Finset.range N, ‖a k‖ := by
        rw [← Finset.sum_union hdisj, ← hsplit]
      linarith [hSA_ge N]
    have hico_B : ∑ j ∈ Finset.Ico M N, ‖b j‖ ≤ SB - ∑ j ∈ Finset.range M, ‖b j‖ := by
      have hsplit : Finset.range N = Finset.range M ∪ Finset.Ico M N := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range M) (Finset.Ico M N) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have hsum : ∑ j ∈ Finset.range M, ‖b j‖ + ∑ j ∈ Finset.Ico M N, ‖b j‖ =
          ∑ j ∈ Finset.range N, ‖b j‖ := by
        rw [← Finset.sum_union hdisj, ← hsplit]
      linarith [hSB_ge N]
    have hMA : NA ≤ M := by omega
    have hMB : NB ≤ M := by omega
    have hdA := hNA M hMA
    have hdB := hNB M hMB
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (hSA_ge M))] at hdA
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (hSB_ge M))] at hdB
    have h1 : (∑ k ∈ Finset.Ico M N, ‖a k‖) * SB < eps / 2 := by
      have hSB1 : (0 : ℝ) < SB + 1 := by positivity
      calc
        (∑ k ∈ Finset.Ico M N, ‖a k‖) * SB
            ≤ (SA - ∑ k ∈ Finset.range M, ‖a k‖) * SB :=
          mul_le_mul_of_nonneg_right hico_A hSB_nn
        _ ≤ (SA - ∑ k ∈ Finset.range M, ‖a k‖) * (SB + 1) := by
          nlinarith [sub_nonneg.mpr (hSA_ge M)]
        _ < (eps / (2 * (SB + 1))) * (SB + 1) :=
          mul_lt_mul_of_pos_right hdA hSB1
        _ = eps / 2 := by field_simp [hSB1.ne']
    have h2 : SA * (∑ j ∈ Finset.Ico M N, ‖b j‖) < eps / 2 := by
      have hSA1 : (0 : ℝ) < SA + 1 := by positivity
      calc
        SA * (∑ j ∈ Finset.Ico M N, ‖b j‖)
            ≤ SA * (SB - ∑ j ∈ Finset.range M, ‖b j‖) :=
          mul_le_mul_of_nonneg_left hico_B hSA_nn
        _ ≤ (SA + 1) * (SB - ∑ j ∈ Finset.range M, ‖b j‖) := by
          nlinarith [sub_nonneg.mpr (hSB_ge M)]
        _ < (SA + 1) * (eps / (2 * (SA + 1))) :=
          mul_lt_mul_of_pos_left hdB hSA1
        _ = eps / 2 := by field_simp [hSA1.ne']
    linarith
  have hsub_tend := hprod_tend.sub hdiff_zero
  simpa only [sub_zero, sub_sub_cancel] using hsub_tend

private lemma complex_exp_summable_norm (w : ℂ) :
    Summable (fun k : ℕ => ‖w ^ k / (Nat.factorial k : ℂ)‖) := by
  have h := (real_exp_hasSum ‖w‖).summable
  convert h using 1
  funext k
  rw [norm_div, norm_pow, Complex.norm_natCast]

private theorem part3_generating_and_dirichlet :
    (∀ (x : ℝ) (z : ℂ),
      HasSum (fun m : ℕ => (z ^ m / (Nat.factorial m : ℂ)) * (hermitePoly m x : ℂ))
        (Complex.exp (2 * (x : ℂ) * z - z ^ 2))) ∧
    (∀ (sigma x : ℝ) (n : ℕ),
      HasSum (fun m : ℕ => critTerm sigma x n m)
        (Complex.exp
          (-(sigma : ℂ) * (Real.log (n + 1 : ℝ) : ℂ) -
            Complex.I * (x : ℂ) * (Real.log (n + 1 : ℝ) : ℂ)))) := by
  have hgen : ∀ (x : ℝ) (z : ℂ),
      HasSum (fun m : ℕ => (z ^ m / (Nat.factorial m : ℂ)) * (hermitePoly m x : ℂ))
        (Complex.exp (2 * (x : ℂ) * z - z ^ 2)) := by
    intro x z
    let a : ℕ → ℂ := fun k => (2 * (x : ℂ) * z) ^ k / (Nat.factorial k : ℂ)
    let b0 : ℕ → ℂ := fun q => (-(z ^ 2)) ^ q / (Nat.factorial q : ℂ)
    let b : ℕ → ℂ := fun n => if n % 2 = 0 then b0 (n / 2) else 0
    have ha : HasSum a (Complex.exp (2 * (x : ℂ) * z)) := complex_exp_hasSum (2 * (x : ℂ) * z)
    have hb : HasSum b (Complex.exp (-(z ^ 2))) := hasSum_even_pad b0 _ (complex_exp_hasSum (-(z ^ 2)))
    have ha_norm : Summable (fun k => ‖a k‖) := complex_exp_summable_norm (2 * (x : ℂ) * z)
    have hb_norm : Summable (fun n => ‖b n‖) :=
      summable_norm_even_pad b0 (complex_exp_summable_norm (-(z ^ 2)))
    have hcauchy :
        HasSum (fun m : ℕ => ∑ k ∈ Finset.range (m + 1), a k * b (m - k))
          (Complex.exp (2 * (x : ℂ) * z) * Complex.exp (-(z ^ 2))) :=
      hasSum_cauchy_product_range a b _ _ ha hb ha_norm hb_norm
    rw [← Complex.exp_add, ← sub_eq_add_neg] at hcauchy
    have hfun_eq :
        (fun m : ℕ => (z ^ m / (Nat.factorial m : ℂ)) * (hermitePoly m x : ℂ)) =
        (fun m : ℕ => ∑ k ∈ Finset.range (m + 1), a k * b (m - k)) := by
      funext m
      rw [hermitePoly_explicit m x]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [a, b, b0, hermiteCoeff]
      by_cases hpar : (m - k) % 2 = 0
      · simp only [hpar, ↓reduceIte]
        have hfac_m : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hfac_k : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hfac_j : (Nat.factorial ((m - k) / 2) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ((m - k) / 2))
        have hpow_z : z ^ k * (-(z ^ 2)) ^ ((m - k) / 2) = (-1 : ℂ) ^ ((m - k) / 2) * z ^ m := by
          have hneg : -(z ^ 2) = (-1 : ℂ) * z ^ 2 := by ring
          rw [hneg, mul_pow, ← pow_mul]
          have hexp : k + 2 * ((m - k) / 2) = m := by omega
          calc
            z ^ k * ((-1 : ℂ) ^ ((m - k) / 2) * z ^ (2 * ((m - k) / 2)))
                = (-1 : ℂ) ^ ((m - k) / 2) * (z ^ k * z ^ (2 * ((m - k) / 2))) := by ring
            _ = (-1 : ℂ) ^ ((m - k) / 2) * z ^ (k + 2 * ((m - k) / 2)) := by rw [← pow_add]
            _ = (-1 : ℂ) ^ ((m - k) / 2) * z ^ m := by rw [hexp]
        have hmul_pow : (2 * (x : ℂ) * z) ^ k = (2 * (x : ℂ)) ^ k * z ^ k := by rw [mul_pow]
        push_cast
        rw [hmul_pow]
        field_simp [hfac_m, hfac_k, hfac_j]
        calc
          z ^ m * (-1 : ℂ) ^ ((m - k) / 2) * (2 * (x : ℂ)) ^ k
              = (2 * (x : ℂ)) ^ k * ((-1 : ℂ) ^ ((m - k) / 2) * z ^ m) := by
            ring
          _ = (2 * (x : ℂ)) ^ k * (z ^ k * (-(z ^ 2)) ^ ((m - k) / 2)) := by
            rw [hpow_z]
          _ = (2 * (x : ℂ)) ^ k * z ^ k * (-(z ^ 2)) ^ ((m - k) / 2) := by
            ring
      · simp [hpar]
    rw [hfun_eq]
    exact hcauchy
  refine ⟨hgen, ?_⟩
  intro sigma x n
  let u : ℝ := Real.log (n + 1 : ℝ)
  let z : ℂ := (-Complex.I * (u : ℂ)) / 2
  let pref : ℂ := ((Real.exp (-(sigma * u) - u ^ 2 / 4) : ℝ) : ℂ)
  have h1 := (hgen x z).mul_left pref
  have hprod :
      pref * Complex.exp (2 * (x : ℂ) * z - z ^ 2) =
        Complex.exp (-(sigma : ℂ) * (u : ℂ) - Complex.I * (x : ℂ) * (u : ℂ)) := by
    simp only [pref, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [z]
    push_cast
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      -((sigma : ℂ) * (u : ℂ)) - (u : ℂ) ^ 2 / 4 +
          (2 * (x : ℂ) * (-Complex.I * (u : ℂ) / 2) - (-Complex.I * (u : ℂ) / 2) ^ 2)
          = -((sigma : ℂ) * (u : ℂ)) - (u : ℂ) ^ 2 / 4 -
              Complex.I * (x : ℂ) * (u : ℂ) - Complex.I ^ 2 * (u : ℂ) ^ 2 / 4 := by ring
      _ = -(sigma : ℂ) * (u : ℂ) - Complex.I * (x : ℂ) * (u : ℂ) := by rw [hi2]; ring
  rw [hprod] at h1
  have heq : (fun m : ℕ => critTerm sigma x n m) =
      (fun m : ℕ => pref * ((z ^ m / (Nat.factorial m : ℂ)) * (hermitePoly m x : ℂ))) := by
    funext m
    unfold critTerm
    simp only [pref, z, u]
    push_cast
    ring
  rwa [heq]

-- ============================================================================
-- Section 3: Part 4, Part 5 & Part 6 — Summability, Divergence & Hasse Growth
-- ============================================================================

private lemma summable_inv_sq : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ 2)⁻¹) := by
  have hshift : Summable (fun n : ℕ => ((n + 2 : ℝ) ^ 2)⁻¹) := by
    refine summable_of_sum_range_le (c := 1) (fun n => by positivity) (fun N => ?_)
    have htele : ∀ n : ℕ, ((n + 2 : ℝ) ^ 2)⁻¹ ≤ ((n + 1 : ℝ))⁻¹ - ((n + 2 : ℝ))⁻¹ := by
      intro n
      have h1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have h2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      have hsub : ((n + 1 : ℝ))⁻¹ - ((n + 2 : ℝ))⁻¹ = 1 / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
        field_simp [h1.ne', h2.ne']
        ring
      rw [hsub, inv_eq_one_div]
      refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
      nlinarith
    calc
      ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ 2)⁻¹
          ≤ ∑ n ∈ Finset.range N, (((n + 1 : ℝ))⁻¹ - ((n + 2 : ℝ))⁻¹) :=
        Finset.sum_le_sum (fun n _ => htele n)
      _ = 1 - ((N + 1 : ℝ))⁻¹ := by
        induction N with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      _ ≤ 1 := by
        have : (0 : ℝ) ≤ ((N + 1 : ℝ))⁻¹ := by positivity
        linarith
  have heq : (fun n : ℕ => (((n + 1 : ℕ) + 1 : ℝ) ^ 2)⁻¹) = fun n : ℕ => ((n + 2 : ℝ) ^ 2)⁻¹ := by
    funext n; push_cast; ring
  exact (summable_nat_add_iff (f := fun n : ℕ => ((n + 1 : ℝ) ^ 2)⁻¹) 1).mp (by rwa [heq])

private lemma not_summable_inv_nat : ¬ Summable (fun n : ℕ => ((n + 1 : ℝ))⁻¹) := by
  intro hs
  have htend := hs.hasSum.tendsto_sum_nat
  have hcauchy := htend.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy (1 / 2) (by norm_num)
  let M : ℕ := max N 1
  have hM1 : 1 ≤ M := le_max_right N 1
  have hMN : N ≤ M := le_max_left N 1
  have h2MN : N ≤ 2 * M := by omega
  have hdist := hN (2 * M) h2MN M hMN
  rw [Real.dist_eq] at hdist
  have hsub :
      ∑ k ∈ Finset.range (2 * M), ((k + 1 : ℝ))⁻¹ -
        ∑ k ∈ Finset.range M, ((k + 1 : ℝ))⁻¹ =
      ∑ k ∈ Finset.Ico M (2 * M), ((k + 1 : ℝ))⁻¹ := by
    have hsplit : Finset.range (2 * M) = Finset.range M ∪ Finset.Ico M (2 * M) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range M) (Finset.Ico M (2 * M)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    ring
  have hge : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ico M (2 * M), ((k + 1 : ℝ))⁻¹ := by
    calc
      (1 / 2 : ℝ) = (M : ℝ) * ((2 * M : ℝ))⁻¹ := by
        have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
        field_simp [hMpos.ne']
      _ = ∑ _k ∈ Finset.Ico M (2 * M), ((2 * M : ℝ))⁻¹ := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have : 2 * M - M = M := by omega
        rw [this]
      _ ≤ ∑ k ∈ Finset.Ico M (2 * M), ((k + 1 : ℝ))⁻¹ := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        simp only [Finset.mem_Ico] at hk
        have hpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        have hle : (k + 1 : ℝ) ≤ (2 * M : ℝ) := by exact_mod_cast show k + 1 ≤ 2 * M by omega
        rw [inv_eq_one_div, inv_eq_one_div]
        exact one_div_le_one_div_of_le hpos hle
  rw [hsub, abs_of_nonneg (by linarith)] at hdist
  linarith

private theorem part4_fixed_m_summable (sigma : ℝ) (m : ℕ) (hsigma : 0 ≤ sigma) :
    Summable (fun n : ℕ =>
      ‖((Real.exp (-(sigma * Real.log (n + 1 : ℝ)) -
          (Real.log (n + 1 : ℝ)) ^ 2 / 4) : ℝ) : ℂ) *
        (((-Complex.I * (Real.log (n + 1 : ℝ) : ℂ)) / 2) ^ m)‖) := by
  let N0 : ℕ := Nat.ceil (Real.exp (4 * ((m + 2 : ℕ) : ℝ)))
  rw [← summable_nat_add_iff N0]
  have htail : Summable (fun n : ℕ => (((n + N0 + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => ((n + 1 : ℝ) ^ 2)⁻¹) N0).mpr summable_inv_sq
    have heq : (fun n : ℕ => (((n + N0 + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
        fun n : ℕ => (((n + N0 : ℕ) + 1 : ℝ) ^ 2)⁻¹ := by
      funext n; push_cast; ring
    rwa [heq]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) htail
  let k : ℕ := n + N0
  let u : ℝ := Real.log (k + 1 : ℝ)
  have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hu_ge : 4 * ((m + 2 : ℕ) : ℝ) ≤ u := by
    have h1 : Real.exp (4 * ((m + 2 : ℕ) : ℝ)) ≤ (k + 1 : ℝ) := by
      have hceil : Real.exp (4 * ((m + 2 : ℕ) : ℝ)) ≤ (N0 : ℝ) := Nat.le_ceil _
      have hle : (N0 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast show N0 ≤ n + N0 + 1 by omega
      exact hceil.trans hle
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at hlog
  have hu_nonneg : 0 ≤ u := by
    have : (0 : ℝ) ≤ 4 * ((m + 2 : ℕ) : ℝ) := by positivity
    linarith
  have hnorm_eq :
      ‖((Real.exp (-(sigma * u) - u ^ 2 / 4) : ℝ) : ℂ) *
          (((-Complex.I * (u : ℂ)) / 2) ^ m)‖ =
        Real.exp (-(sigma * u) - u ^ 2 / 4) * (u / 2) ^ m := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_pow, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hu_nonneg]
    norm_num
  have hcast : ((n + N0 : ℕ) : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by
    simp only [k]; push_cast; ring
  have hcast2 : ((n + N0 : ℝ) + 1) = (k + 1 : ℝ) := by
    simp only [k]; push_cast; ring
  rw [show (n + N0 : ℕ) = k from rfl] at *
  have hgoal_eq :
      ‖((Real.exp (-(sigma * Real.log (↑(n + N0) + 1)) - Real.log (↑(n + N0) + 1) ^ 2 / 4) : ℝ) : ℂ) *
          ((-Complex.I * (Real.log (↑(n + N0) + 1) : ℂ)) / 2) ^ m‖ =
        Real.exp (-(sigma * u) - u ^ 2 / 4) * (u / 2) ^ m := by
    simpa [u, k] using hnorm_eq
  rw [hgoal_eq]
  have hu_pow : (u / 2) ^ m ≤ Real.exp ((m : ℝ) * u) := by
    have h1 : u / 2 ≤ Real.exp u := by
      have h2 := Real.add_one_le_exp u
      linarith
    calc
      (u / 2) ^ m ≤ (Real.exp u) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp ((m : ℝ) * u) := by rw [← Real.exp_nat_mul]
  have hexp_le :
      Real.exp (-(sigma * u) - u ^ 2 / 4) ≤ Real.exp (-(((m + 2 : ℕ) : ℝ) * u)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : ((m + 2 : ℕ) : ℝ) * u ≤ u ^ 2 / 4 := by nlinarith
    have hsig : 0 ≤ sigma * u := mul_nonneg hsigma hu_nonneg
    linarith
  have hinv_eq : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ = Real.exp (-(2 * u)) := by
    rw [Real.exp_neg, show (2 : ℝ) * u = ((2 : ℕ) : ℝ) * u by norm_num, Real.exp_nat_mul,
      Real.exp_log hk_pos]
    push_cast
    rfl
  rw [hinv_eq]
  calc
    Real.exp (-(sigma * u) - u ^ 2 / 4) * (u / 2) ^ m
        ≤ Real.exp (-(((m + 2 : ℕ) : ℝ) * u)) * Real.exp ((m : ℝ) * u) :=
      mul_le_mul hexp_le hu_pow (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-(((m + 2 : ℕ) : ℝ) * u) + (m : ℝ) * u) := (Real.exp_add _ _).symm
    _ = Real.exp (-(2 * u)) := by congr 1; push_cast; ring

private theorem part5_fubini_failure_and_validity :
    (∀ (sigma : ℝ) (n : ℕ),
      HasSum (fun m : ℕ => ‖critTerm sigma 0 n m‖)
        (Real.exp (-(sigma * Real.log (n + 1 : ℝ))))) ∧
    ¬ Summable (fun n : ℕ => ∑' m : ℕ, ‖critTerm (1 / 2) 0 n m‖) ∧
    (∀ sigma : ℝ, 2 ≤ sigma →
      Summable (fun n : ℕ => ∑' m : ℕ, ‖critTerm sigma 0 n m‖)) := by
  have hinner : ∀ (sigma : ℝ) (n : ℕ),
      HasSum (fun m : ℕ => ‖critTerm sigma 0 n m‖)
        (Real.exp (-(sigma * Real.log (n + 1 : ℝ)))) := by
    intro sigma n
    let u : ℝ := Real.log (n + 1 : ℝ)
    have hu_nonneg : 0 ≤ u := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let pref : ℝ := Real.exp (-(sigma * u) - u ^ 2 / 4)
    have hexp := (real_exp_hasSum (u ^ 2 / 4)).mul_left pref
    have hpad := hasSum_even_pad
      (fun k : ℕ => pref * ((u ^ 2 / 4) ^ k / (Nat.factorial k : ℝ)))
      (pref * Real.exp (u ^ 2 / 4)) hexp
    have hprod : pref * Real.exp (u ^ 2 / 4) = Real.exp (-(sigma * u)) := by
      simp only [pref, ← Real.exp_add]
      congr 1
      ring
    rw [hprod] at hpad
    suffices heq : (fun m : ℕ => ‖critTerm sigma 0 n m‖) =
        (fun m : ℕ => if m % 2 = 0 then pref * ((u ^ 2 / 4) ^ (m / 2) / (Nat.factorial (m / 2) : ℝ)) else 0) by
      rwa [heq]
    funext m
    by_cases hpar : m % 2 = 0
    · simp only [hpar, ↓reduceIte]
      set k := m / 2
      have hm_eq : m = 2 * k := by omega
      rw [hm_eq]
      unfold critTerm
      have hH := (part2_hermite_origin k).2
      rw [hH]
      have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (2 * k))
      have hfac_k_pos : (0 : ℝ) < (Nat.factorial k : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hcancel :
          (-1 : ℝ) ^ k * ((Nat.factorial (2 * k) : ℝ) / (Nat.factorial k : ℝ)) /
            (Nat.factorial (2 * k) : ℝ) = (-1 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
        field_simp [hfac_pos.ne', hfac_k_pos.ne']
      rw [hcancel]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, norm_div, norm_mul,
        norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hu_nonneg, Real.norm_eq_abs, abs_div, abs_pow,
        abs_neg, abs_one, one_pow, abs_of_pos hfac_k_pos]
      norm_num
      have hpow : (u / 2) ^ (2 * k) = (u ^ 2 / 4) ^ k := by
        rw [pow_mul]
        congr 1
        ring
      simp only [pref, u]
      rw [hpow]
      ring
    · simp only [hpar, ↓reduceIte]
      set k := m / 2
      have hm_eq : m = 2 * k + 1 := by omega
      rw [hm_eq]
      unfold critTerm
      rw [(part2_hermite_origin k).1]
      simp
  refine ⟨hinner, ?_, ?_⟩
  · have htsum : ∀ n : ℕ,
        (∑' m : ℕ, ‖critTerm (1 / 2) 0 n m‖) =
          Real.exp (-((1 / 2 : ℝ) * Real.log (n + 1 : ℝ))) :=
      fun n => (hinner (1 / 2) n).tsum_eq
    simp_rw [htsum]
    intro hs
    apply not_summable_inv_nat
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hlog : 0 ≤ Real.log (n + 1 : ℝ) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hinv : ((n + 1 : ℝ))⁻¹ = Real.exp (-Real.log (n + 1 : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log hpos]
    rw [hinv]
    exact Real.exp_le_exp.mpr (by linarith)
  · intro sigma hsigma
    have htsum : ∀ n : ℕ,
        (∑' m : ℕ, ‖critTerm sigma 0 n m‖) =
          Real.exp (-(sigma * Real.log (n + 1 : ℝ))) :=
      fun n => (hinner sigma n).tsum_eq
    simp_rw [htsum]
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) summable_inv_sq
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hlog : 0 ≤ Real.log (n + 1 : ℝ) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hinv : ((n + 1 : ℝ) ^ 2)⁻¹ = Real.exp (-(2 * Real.log (n + 1 : ℝ))) := by
      rw [Real.exp_neg, show (2 : ℝ) * Real.log (n + 1 : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n + 1 : ℝ)
        by norm_num, Real.exp_nat_mul, Real.exp_log hpos]
    rw [hinv]
    exact Real.exp_le_exp.mpr (by nlinarith)

private theorem part6_hasse_superpolynomial (d : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ((k + 1 : ℝ) ^ d) < Real.exp ((Real.log (k + 1 : ℝ)) ^ 2 / 4) := by
  refine ⟨Nat.ceil (Real.exp (4 * (d : ℝ) + 1)), fun k hk => ?_⟩
  have hpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have h1 : Real.exp (4 * (d : ℝ) + 1) ≤ (k + 1 : ℝ) := by
    have hceil : Real.exp (4 * (d : ℝ) + 1) ≤ (Nat.ceil (Real.exp (4 * (d : ℝ) + 1)) : ℝ) :=
      Nat.le_ceil _
    have hle : (Nat.ceil (Real.exp (4 * (d : ℝ) + 1)) : ℝ) ≤ (k + 1 : ℝ) := by
      exact_mod_cast show Nat.ceil (Real.exp (4 * (d : ℝ) + 1)) ≤ k + 1 by omega
    exact hceil.trans hle
  have hlog : 4 * (d : ℝ) + 1 ≤ Real.log (k + 1 : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h
  have hpow : ((k + 1 : ℝ) ^ d) = Real.exp ((d : ℝ) * Real.log (k + 1 : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hpos]
  rw [hpow]
  refine Real.exp_lt_exp.mpr ?_
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith

end OMA.P_mo_16456

theorem OMA.solution : type_of% @OMA.S_mo_16456.main :=
  ⟨OMA.P_mo_16456.part1_hermite_deriv_ode,
   OMA.P_mo_16456.part2_hermite_origin,
   OMA.P_mo_16456.part3_generating_and_dirichlet,
   OMA.P_mo_16456.part4_fixed_m_summable,
   OMA.P_mo_16456.part5_fubini_failure_and_validity,
   OMA.P_mo_16456.part6_hasse_superpolynomial⟩
