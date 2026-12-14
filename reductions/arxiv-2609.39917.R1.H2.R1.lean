import OMAReductions.R_arxiv_2609_39917_R1

/-!
# Full-row-rank totally unimodular reduction and complete rank ≤ 2 resolution

Reduction `arxiv-2609.39917.R1.H2.R1` of step `H2` (`m ≥ 2`) for generalized Barvinok
log-concavity of unimodular polytope fiber counts.

Proves unconditionally:
1. **Unimodular-to-Full-Row-Rank-TU Reduction (all ranks `r`)**: For any unimodular matrix
   `M : Matrix (Fin m) (Fin n) ℤ` of rational rank `r`, extracting an `r × r` unimodular pivot
   submatrix `B` yields `M = C * N` with `N = B⁻¹ * M_rows : Matrix (Fin r) (Fin n) ℤ`
   containing `I_r`, totally unimodular (every `k × k` minor in `{-1, 0, 1}`), and preserving
   exact fiber counts and moment sums.
2. **Complete Rank ≤ 2 Resolution (all `m ≥ 2` and all `n`, in particular every `2 × n`
   unimodular matrix)**:
   - `r = 0`: zero matrix, point-mass weight at `0`.
   - `r = 1`: `1 × n` matrix with entries in `{-1, 0, 1}`, handled by infinite-fiber cone
     convexity or 1D stars-and-bars log-concavity.
   - `r = 2`: `2 × n` totally unimodular matrix whose columns reduce to `A₂ ∪ {0}`:
     * If `ker_ℕ(N) ≠ {0}`, every nonempty fiber is infinite and the 6-normal `A₂` cone
       characterization forces `b` into the integer cone, so `fiberCount N b = ⊤`.
     * If `ker_ℕ(N) = {0}`, one of 6 explicit `GL₂(ℤ)` maps sends all columns into
       `{(1,0), (0,1), (1,1)}`. Degenerate 2-type cones shear to products of 1D fibers;
       the full 3-type convolution `f(a₁, a₂) = ∑_s g₁(a₁ - s) g₂(a₂ - s) g₃(s)` satisfies
       all three local `L♮`-concavity inequalities by Cauchy–Binet `2 × 2` minor pairing,
       yielding an explicit global supporting hyperplane by 6-sector lattice-path telescoping.

Splits the remaining full-row-rank totally unimodular matrices into:
* `H1`: `r = 3` (3-row full-rank totally unimodular matrices, e.g. `A₃` flow polytopes).
* `H2`: `4 ≤ r` (higher-rank full-rank totally unimodular matrices).
-/

open scoped BigOperators ENNReal Topology

namespace OMA.R_arxiv_2609_39917_R1_H2_R1

/-! ## Section 1: Weighted product, supporting hyperplanes, and matrix transport -/

private lemma weightedProduct_le_of_finite {ι : Type} (C : ι → ℝ≥0∞) (w : ι → ℝ) (c : ℝ≥0∞)
    (inst : Decidable (∃ a, 0 < w a ∧ C a = 0))
    (h : (∀ a, 0 < w a → C a ≠ 0) → ∀ s : Finset ι, ∏ a ∈ s, ENNReal.rpow (C a) (w a) ≤ c) :
    @ite ℝ≥0∞ (∃ a, 0 < w a ∧ C a = 0) inst 0
      (⨆ s : Finset ι, ∏ a ∈ s, ENNReal.rpow (C a) (w a)) ≤ c := by
  by_cases hex : ∃ a, 0 < w a ∧ C a = 0
  · rw [if_pos hex]; exact bot_le
  · rw [if_neg hex]
    push Not at hex
    exact iSup_le (h hex)

private lemma weightedProduct_le_of_support_hyperplane {r : ℕ}
    (C : (Fin r → ℤ) → ℝ≥0∞) (w : (Fin r → ℤ) → ℝ) (b : Fin r → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hsum : HasSum w 1)
    (hmom : ∀ i, HasSum (fun a : Fin r → ℤ => w a * (a i : ℝ)) (b i : ℝ))
    (c : (Fin r → ℤ) → ℕ)
    (hc_pos : ∀ a, 0 < w a → C a = (c a : ℝ≥0∞) ∧ 0 < c a)
    (hb_pos : C b = (c b : ℝ≥0∞) ∧ 0 < c b)
    (lam : Fin r → ℝ)
    (hsup : ∀ a, 0 < w a →
      Real.log (c a : ℝ) ≤ Real.log (c b : ℝ) + ∑ i : Fin r, lam i * ((a i : ℝ) - (b i : ℝ)))
    (s : Finset (Fin r → ℤ)) :
    ∏ a ∈ s, ENNReal.rpow (C a) (w a) ≤ C b := by
  classical
  have hcb_pos : (0 : ℝ) < (c b : ℝ) := by exact_mod_cast hb_pos.2
  have hprod_eq : ∏ a ∈ s, ENNReal.rpow (C a) (w a) =
      ENNReal.ofReal (Real.exp (∑ a ∈ s, w a * Real.log (c a : ℝ))) := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun a _ => (Real.exp_pos _).le)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rcases (hw a).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, Real.exp_zero, ENNReal.ofReal_one]
      exact ENNReal.rpow_zero
    · obtain ⟨hCa, hca⟩ := hc_pos a hpos
      have hca_pos : (0 : ℝ) < (c a : ℝ) := by exact_mod_cast hca
      rw [hCa, ← ENNReal.ofReal_natCast (c a)]
      change (ENNReal.ofReal (c a : ℝ)) ^ (w a) = _
      rw [ENNReal.ofReal_rpow_of_pos hca_pos, Real.rpow_def_of_pos hca_pos, mul_comm]
  rw [hprod_eq, hb_pos.1, ← ENNReal.ofReal_natCast (c b)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.exp_log hcb_pos]
  refine Real.exp_le_exp.mpr ?_
  have hterm_nonneg : ∀ a : Fin r → ℤ, 0 ≤ w a * Real.log (c a : ℝ) := by
    intro a
    rcases (hw a).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · have h1 : (1 : ℝ) ≤ (c a : ℝ) := by exact_mod_cast (hc_pos a hpos).2
      exact mul_nonneg (hw a) (Real.log_nonneg h1)
  have hbound : ∀ t : Finset (Fin r → ℤ), s ⊆ t →
      ∑ a ∈ s, w a * Real.log (c a : ℝ) ≤
        (∑ a ∈ t, w a) * Real.log (c b : ℝ) +
          ∑ i : Fin r, lam i * ((∑ a ∈ t, w a * (a i : ℝ)) - (∑ a ∈ t, w a) * (b i : ℝ)) := by
    intro t hst
    calc
      ∑ a ∈ s, w a * Real.log (c a : ℝ)
          ≤ ∑ a ∈ t, w a * Real.log (c a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hst (fun a _ _ => hterm_nonneg a)
      _ ≤ ∑ a ∈ t, w a * (Real.log (c b : ℝ) + ∑ i : Fin r, lam i * ((a i : ℝ) - (b i : ℝ))) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rcases (hw a).eq_or_lt with h0 | hpos
            · rw [← h0, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hsup a hpos) (hw a)
      _ = (∑ a ∈ t, w a) * Real.log (c b : ℝ) +
            ∑ i : Fin r, lam i * ((∑ a ∈ t, w a * (a i : ℝ)) - (∑ a ∈ t, w a) * (b i : ℝ)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
  have htend : Filter.Tendsto (fun t : Finset (Fin r → ℤ) =>
      (∑ a ∈ t, w a) * Real.log (c b : ℝ) +
        ∑ i : Fin r, lam i * ((∑ a ∈ t, w a * (a i : ℝ)) - (∑ a ∈ t, w a) * (b i : ℝ)))
      Filter.atTop (𝓝 (1 * Real.log (c b : ℝ) +
        ∑ i : Fin r, lam i * ((b i : ℝ) - 1 * (b i : ℝ)))) := by
    refine (hsum.mul_const (Real.log (c b : ℝ))).add ?_
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    exact (Filter.Tendsto.sub (hmom i) (hsum.mul_const (b i : ℝ))).const_mul (lam i)
  have hlim_eq : 1 * Real.log (c b : ℝ) +
      ∑ i : Fin r, lam i * ((b i : ℝ) - 1 * (b i : ℝ)) = Real.log (c b : ℝ) := by
    simp
  rw [hlim_eq] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨s, fun t hst => hbound t hst⟩)

private lemma hasSum_of_injective_support {α β : Type}
    (φ : α → β) (hφ : Function.Injective φ) (f : β → ℝ) (s : ℝ)
    (hsupp : ∀ b, f b ≠ 0 → ∃ a, φ a = b) (hf : HasSum f s) :
    HasSum (fun a => f (φ a)) s := by
  refine (hφ.hasSum_iff ?_).mpr hf
  intro b hb
  by_contra hne
  exact hb (hsupp b hne)

private lemma matrix_transport {m r n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℤ) (N : Matrix (Fin r) (Fin n) ℤ)
    (C : Matrix (Fin m) (Fin r) ℤ) (L : Matrix (Fin r) (Fin m) ℤ)
    (hMN : M = C * N) (hLC : L * C = 1)
    (hN : ∀ (w' : (Fin r → ℤ) → ℝ) (b' : Fin r → ℤ),
      (∀ u, 0 ≤ w' u) → HasSum w' 1 →
      (∀ k, HasSum (fun u : Fin r → ℤ => w' u * (u k : ℝ)) (b' k : ℝ)) →
      @ite ℝ≥0∞ (∃ u, 0 < w' u ∧
          ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal = 0)
        (Classical.propDecidable _) 0
        (⨆ s : Finset (Fin r → ℤ), ∏ u ∈ s, ENNReal.rpow
          (({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal)
          (w' u))
        ≤ ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = b'} : Set _).encard.toENNReal) :
    ∀ (w : (Fin m → ℤ) → ℝ) (b : Fin m → ℤ),
      (∀ a, 0 ≤ w a) → HasSum w 1 →
      (∀ i, HasSum (fun a : Fin m → ℤ => w a * (a i : ℝ)) (b i : ℝ)) →
      @ite ℝ≥0∞ (∃ a, 0 < w a ∧
          ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal = 0)
        (Classical.propDecidable _) 0
        (⨆ s : Finset (Fin m → ℤ), ∏ a ∈ s, ENNReal.rpow
          (({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal)
          (w a))
        ≤ ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = b} : Set _).encard.toENNReal := by
  classical
  intro w b hw hsum hmom
  have hLCv : ∀ u : Fin r → ℤ, L.mulVec (C.mulVec u) = u := by
    intro u; rw [Matrix.mulVec_mulVec, hLC, Matrix.one_mulVec]
  have hCinj : Function.Injective C.mulVec := Function.LeftInverse.injective hLCv
  have hfiber_iff : ∀ (y : Fin n → ℕ) (a : Fin m → ℤ),
      M.mulVec (fun j => (y j : ℤ)) = a ↔
        N.mulVec (fun j => (y j : ℤ)) = L.mulVec a ∧ C.mulVec (L.mulVec a) = a := by
    intro y a
    constructor
    · intro h
      have h1 : N.mulVec (fun j => (y j : ℤ)) = L.mulVec a := by
        rw [← h, hMN, ← Matrix.mulVec_mulVec, hLCv]
      refine ⟨h1, ?_⟩
      rw [← h1, Matrix.mulVec_mulVec, ← hMN, h]
    · rintro ⟨h1, h2⟩
      rw [hMN, ← Matrix.mulVec_mulVec, h1, h2]
  have hfiber_eq : ∀ u : Fin r → ℤ,
      ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = C.mulVec u} : Set _) =
        {y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} := by
    intro u
    ext y
    simp only [Set.mem_ofPred_eq, hfiber_iff, hLCv, and_true]
  refine weightedProduct_le_of_finite _ _ _ _ fun hpos s => ?_
  have hsupp_a : ∀ a, 0 < w a → C.mulVec (L.mulVec a) = a := by
    intro a hwa
    have hne : ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal ≠ 0 :=
      hpos a hwa
    have hne' : ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      simp [hem] at hne
    obtain ⟨y, hy⟩ := hne'
    exact ((hfiber_iff y a).mp hy).2
  let w' : (Fin r → ℤ) → ℝ := fun u => w (C.mulVec u)
  let b' : Fin r → ℤ := L.mulVec b
  have hw' : ∀ u, 0 ≤ w' u := fun u => hw (C.mulVec u)
  have hsupp_w : ∀ a, w a ≠ 0 → ∃ u, C.mulVec u = a := by
    intro a ha
    exact ⟨L.mulVec a, hsupp_a a (lt_of_le_of_ne (hw a) ha.symm)⟩
  have hsum' : HasSum w' 1 := hasSum_of_injective_support C.mulVec hCinj w 1 hsupp_w hsum
  have hL_hasSum : ∀ k : Fin r,
      HasSum (fun a : Fin m → ℤ => w a * ((L.mulVec a) k : ℝ)) (b' k : ℝ) := by
    intro k
    have h1 : HasSum (fun a : Fin m → ℤ => ∑ i : Fin m, (L k i : ℝ) * (w a * (a i : ℝ)))
        (∑ i : Fin m, (L k i : ℝ) * (b i : ℝ)) :=
      hasSum_sum fun i _ => (hmom i).mul_left (L k i : ℝ)
    convert h1 using 1
    · ext a
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp only [b', Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  have hmom' : ∀ k : Fin r, HasSum (fun u : Fin r → ℤ => w' u * (u k : ℝ)) (b' k : ℝ) := by
    intro k
    have h2 := hasSum_of_injective_support C.mulVec hCinj
      (fun a => w a * ((L.mulVec a) k : ℝ)) (b' k : ℝ)
      (fun a ha => hsupp_w a (left_ne_zero_of_mul ha)) (hL_hasSum k)
    simpa only [w', hLCv] using h2
  have hb_eq : C.mulVec b' = b := by
    ext i
    have hCL_hasSum : HasSum (fun a : Fin m → ℤ => w a * ((C.mulVec (L.mulVec a)) i : ℝ))
        ((C.mulVec b') i : ℝ) := by
      have h1 : HasSum (fun a : Fin m → ℤ => ∑ k : Fin r, (C i k : ℝ) * (w a * ((L.mulVec a) k : ℝ)))
          (∑ k : Fin r, (C i k : ℝ) * (b' k : ℝ)) :=
        hasSum_sum fun k _ => (hL_hasSum k).mul_left (C i k : ℝ)
      convert h1 using 1
      · ext a
        simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      · simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    have hfun_eq : (fun a : Fin m → ℤ => w a * ((C.mulVec (L.mulVec a)) i : ℝ)) =
        (fun a : Fin m → ℤ => w a * (a i : ℝ)) := by
      ext a
      rcases (hw a).eq_or_lt with h0 | hwa
      · rw [← h0, zero_mul, zero_mul]
      · rw [hsupp_a a hwa]
    rw [hfun_eq] at hCL_hasSum
    have hreal : ((C.mulVec b') i : ℝ) = (b i : ℝ) := hCL_hasSum.unique (hmom i)
    exact_mod_cast hreal
  have hpos' : ∀ u, 0 < w' u →
      ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal ≠ 0 := by
    intro u hu
    rw [← hfiber_eq u]
    exact hpos (C.mulVec u) hu
  have hN_res := hN w' b' hw' hsum' hmom'
  rw [if_neg (by push Not; exact hpos')] at hN_res
  let sPos := s.filter fun a => 0 < w a
  have hprod_s : ∏ a ∈ s, ENNReal.rpow
      (({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal) (w a) =
      ∏ u ∈ sPos.image L.mulVec, ENNReal.rpow
        (({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal) (w' u) := by
    have hfilt : ∏ a ∈ s, ENNReal.rpow
        (({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal) (w a) =
        ∏ a ∈ sPos, ENNReal.rpow
          (({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal) (w a) := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun a _ ha => ?_
      have h0 : w a = 0 := le_antisymm (not_lt.mp (by simpa [sPos] using fun h => ha (Finset.mem_filter.mpr ⟨‹_›, h⟩))) (hw a)
      rw [h0]
      exact ENNReal.rpow_zero
    rw [hfilt, Finset.prod_image]
    · refine Finset.prod_congr rfl fun a ha => ?_
      have hwa : 0 < w a := (Finset.mem_filter.mp ha).2
      have hca : C.mulVec (L.mulVec a) = a := hsupp_a a hwa
      simp only [w', hca]
      rw [← hfiber_eq (L.mulVec a), hca]
    · intro a₁ ha₁ a₂ ha₂ hEq
      have h1 := hsupp_a a₁ (Finset.mem_filter.mp ha₁).2
      have h2 := hsupp_a a₂ (Finset.mem_filter.mp ha₂).2
      rw [← h1, ← h2, hEq]
  rw [hprod_s, ← hb_eq, hfiber_eq b']
  exact (le_iSup (fun t : Finset (Fin r → ℤ) => ∏ u ∈ t, ENNReal.rpow
    (({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal) (w' u))
    (sPos.image L.mulVec)).trans hN_res

/-! ## Section 2: Unimodular pivot extraction and total unimodularity -/

private lemma exists_pivot_submatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    let r := (M.map fun x : ℤ => (x : ℚ)).rank
    ∃ (rows : Fin r ↪ Fin m) (cols : Fin r ↪ Fin n),
      (M.submatrix rows cols).det ≠ 0 := by
  classical
  let Mq : Matrix (Fin m) (Fin n) ℚ := M.map fun x : ℤ => (x : ℚ)
  let r := Mq.rank
  have hr_eq : r = Module.finrank ℚ (Submodule.span ℚ (Set.range Mq.col)) :=
    Matrix.rank_eq_finrank_span_cols Mq
  obtain ⟨fc, hfc_mem, hfc_span, hfc_li⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range Mq.col)
  have hfc_mem' : ∀ i : Fin r, ∃ j : Fin n, Mq.col j = fc (Fin.cast hr_eq i) := fun i =>
    Set.mem_range.mp (hfc_mem (Fin.cast hr_eq i))
  choose cols_f hcols_f using hfc_mem'
  have hcols_li : LinearIndependent ℚ (fun i : Fin r => Mq.col (cols_f i)) := by
    have hcomp : (fun i : Fin r => Mq.col (cols_f i)) = fc ∘ Fin.cast hr_eq := by
      funext i; exact hcols_f i
    rw [hcomp]
    exact hfc_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq)
  have hcols_inj : Function.Injective cols_f := by
    intro i j hij
    by_contra hne
    have h0 := linearIndependent_iff'.mp hcols_li {i, j} (fun k => if k = i then (1 : ℚ) else -1) (by
      rw [Finset.sum_pair hne]; simp [Ne.symm hne, hij])
    have hi := h0 i (by simp)
    simp at hi
  let cols : Fin r ↪ Fin n := ⟨cols_f, hcols_inj⟩
  let M1 : Matrix (Fin m) (Fin r) ℚ := Mq.submatrix id cols
  have hM1_li : LinearIndependent ℚ M1.col := hcols_li
  have hM1_rank : M1.rank = r := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hM1_li, Fintype.card_fin]
  have hM1T_rank : M1.transpose.rank = r := by rw [Matrix.rank_transpose, hM1_rank]
  have hrT_eq : r = Module.finrank ℚ (Submodule.span ℚ (Set.range M1.transpose.col)) :=
    hM1T_rank.symm.trans (Matrix.rank_eq_finrank_span_cols M1.transpose)
  obtain ⟨fr, hfr_mem, _, hfr_li⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range M1.transpose.col)
  have hfr_mem' : ∀ i : Fin r, ∃ k : Fin m, M1.transpose.col k = fr (Fin.cast hrT_eq i) := fun i =>
    Set.mem_range.mp (hfr_mem (Fin.cast hrT_eq i))
  choose rows_f hrows_f using hfr_mem'
  have hrows_li : LinearIndependent ℚ (fun i : Fin r => M1.transpose.col (rows_f i)) := by
    have hcomp : (fun i : Fin r => M1.transpose.col (rows_f i)) = fr ∘ Fin.cast hrT_eq := by
      funext i; exact hrows_f i
    rw [hcomp]
    exact hfr_li.comp (Fin.cast hrT_eq) (Fin.cast_injective hrT_eq)
  have hrows_inj : Function.Injective rows_f := by
    intro i j hij
    by_contra hne
    have h0 := linearIndependent_iff'.mp hrows_li {i, j} (fun k => if k = i then (1 : ℚ) else -1) (by
      rw [Finset.sum_pair hne]; simp [Ne.symm hne, hij])
    have hi := h0 i (by simp)
    simp at hi
  let rows : Fin r ↪ Fin m := ⟨rows_f, hrows_inj⟩
  refine ⟨rows, cols, ?_⟩
  let B : Matrix (Fin r) (Fin r) ℤ := M.submatrix rows cols
  let Bq : Matrix (Fin r) (Fin r) ℚ := B.map fun x : ℤ => (x : ℚ)
  have hBq_li : LinearIndependent ℚ Bq.transpose.col := by
    convert hrows_li using 1
    funext i j; rfl
  have hBq_unit : IsUnit Bq.transpose := Matrix.linearIndependent_cols_iff_isUnit.mp hBq_li
  have hBq_det_ne : Bq.det ≠ 0 := by
    have h := (Matrix.isUnit_iff_isUnit_det Bq.transpose).mp hBq_unit
    rw [Matrix.det_transpose] at h
    exact h.ne_zero
  intro hdet0
  apply hBq_det_ne
  have hmap : Bq.det = ((B.det : ℤ) : ℚ) := by
    simpa [Bq] using ((Int.castRingHom ℚ).map_det B).symm
  rw [hmap, hdet0, Int.cast_zero]

private lemma unimodular_pivot_reduction {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hU : ∀ (rows : Fin ((M.map fun x : ℤ => (x : ℚ)).rank) ↪ Fin m)
        (cols : Fin ((M.map fun x : ℤ => (x : ℚ)).rank) ↪ Fin n),
        (M.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ)) :
    let r := (M.map fun x : ℤ => (x : ℚ)).rank
    ∃ (N : Matrix (Fin r) (Fin n) ℤ) (C : Matrix (Fin m) (Fin r) ℤ) (L : Matrix (Fin r) (Fin m) ℤ)
      (pivot : Fin r ↪ Fin n),
      M = C * N ∧ L * C = 1 ∧ N.submatrix id pivot = 1 ∧
      (∀ (k : ℕ) (rows : Fin k ↪ Fin r) (cols : Fin k ↪ Fin n),
        (N.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ)) := by
  classical
  let Mq : Matrix (Fin m) (Fin n) ℚ := M.map fun x : ℤ => (x : ℚ)
  let r := Mq.rank
  obtain ⟨rows, cols, hdet_ne⟩ := exists_pivot_submatrix M
  let B : Matrix (Fin r) (Fin r) ℤ := M.submatrix rows cols
  have hBdet_mem : B.det ∈ ({-1, 0, 1} : Set ℤ) := hU rows cols
  have hBdet_sq : B.det * B.det = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hBdet_mem
    rcases hBdet_mem with h1 | h0 | h1
    · rw [h1]; norm_num
    · exact absurd h0 hdet_ne
    · rw [h1]; norm_num
  let Binv : Matrix (Fin r) (Fin r) ℤ := B.det • B.adjugate
  have hBinv_mul : Binv * B = 1 := by
    dsimp only [Binv]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hBdet_sq, one_smul]
  have hmul_Binv : B * Binv = 1 := by
    dsimp only [Binv]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hBdet_sq, one_smul]
  let N : Matrix (Fin r) (Fin n) ℤ := Binv * M.submatrix rows id
  let C : Matrix (Fin m) (Fin r) ℤ := M.submatrix id cols
  let L : Matrix (Fin r) (Fin m) ℤ :=
    Matrix.of fun i j => ∑ k : Fin r, if rows k = j then Binv i k else 0
  have hLC : L * C = 1 := by
    ext i j
    simp only [Matrix.mul_apply, L, C, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    trans (Binv * B) i j
    · rw [Matrix.mul_apply]
      have hswap : ∀ a : Fin m, (∑ k : Fin r, if rows k = a then Binv i k else 0) * M a (cols j) =
          ∑ k : Fin r, if rows k = a then Binv i k * M (rows k) (cols j) else 0 := by
        intro a
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with h
        · rw [h]
        · ring
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_ite_eq Finset.univ (rows k)]
      simp [B]
    · rw [hBinv_mul]
  have hN_piv : N.submatrix id cols = 1 := by
    ext i j
    have h := congr_fun (congr_fun hBinv_mul i) j
    simpa only [N, B, Matrix.submatrix_apply, id_eq, Matrix.mul_apply] using h
  have hMN : M = C * N := by
    -- Prove over ℚ using rank = r, then cast back to ℤ
    let Cq : Matrix (Fin m) (Fin r) ℚ := C.map fun x : ℤ => (x : ℚ)
    let Nq : Matrix (Fin r) (Fin n) ℚ := N.map fun x : ℤ => (x : ℚ)
    let Lq : Matrix (Fin r) (Fin m) ℚ := L.map fun x : ℤ => (x : ℚ)
    have hLqCq : Lq * Cq = 1 := by
      ext i j
      have h := congr_fun (congr_fun hLC i) j
      have h' : ((L * C) i j : ℚ) = ((1 : Matrix (Fin r) (Fin r) ℤ) i j : ℚ) := by exact_mod_cast h
      simpa [Lq, Cq, Matrix.mul_apply, Matrix.one_apply] using h'
    have hCq_li : LinearIndependent ℚ Cq.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have hmul : Cq.mulVec g = 0 := by
        ext a
        have ha := congr_fun hg a
        simpa [Matrix.mulVec, dotProduct, mul_comm] using ha
      have h1 : Lq.mulVec (Cq.mulVec g) = 0 := by rw [hmul, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, hLqCq, Matrix.one_mulVec] at h1
      exact congr_fun h1 k
    have hspan_eq : Submodule.span ℚ (Set.range Cq.col) = Submodule.span ℚ (Set.range Mq.col) := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span ⟨cols k, rfl⟩
      · rw [finrank_span_eq_card hCq_li, Fintype.card_fin, ← Matrix.rank_eq_finrank_span_cols]
    have hNq_eq : Nq = Lq * Mq := by
      ext i j
      have hLM : L * M = N := by
        ext a b
        simp only [Matrix.mul_apply, L, N, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
        have hswap : ∀ c : Fin m, (∑ k : Fin r, if rows k = c then Binv a k else 0) * M c b =
            ∑ k : Fin r, if rows k = c then Binv a k * M (rows k) b else 0 := by
          intro c
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with h
          · rw [h]
          · ring
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_ite_eq Finset.univ (rows k)]
        simp
      have h := congr_fun (congr_fun hLM i) j
      have h' : ((L * M) i j : ℚ) = (N i j : ℚ) := by exact_mod_cast h
      simpa [Lq, Mq, Nq, Matrix.mul_apply] using h'.symm
    have hMq_eq : Mq = Cq * Nq := by
      ext i j
      have hcol_mem : Mq.col j ∈ Submodule.span ℚ (Set.range Cq.col) := by
        rw [hspan_eq]
        exact Submodule.subset_span ⟨j, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hcol_mem
      obtain ⟨v, hv⟩ := hcol_mem
      have hcol_eq : Mq.col j = Cq.mulVec v := by
        ext a
        have ha := congr_fun hv a
        simpa [Matrix.mulVec, dotProduct, mul_comm] using ha.symm
      have hv_eq : v = Nq.col j := by
        have h1 := congr_arg Lq.mulVec hcol_eq
        rw [Matrix.mulVec_mulVec, hLqCq, Matrix.one_mulVec] at h1
        rw [← h1, hNq_eq]
        ext k
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      have hi := congr_fun hcol_eq i
      rw [hv_eq] at hi
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hi
    ext i j
    have h := congr_fun (congr_fun hMq_eq i) j
    have h' : ((M i j : ℤ) : ℚ) = (((C * N) i j : ℤ) : ℚ) := by
      simpa [Mq, Cq, Nq, Matrix.mul_apply] using h
    exact_mod_cast h'
  have hN_rm : ∀ (r' : Fin r ↪ Fin r) (c' : Fin r ↪ Fin n),
      (N.submatrix r' c').det ∈ ({-1, 0, 1} : Set ℤ) := by
    intro r' c'
    have hr'_bij : Function.Bijective r' := Finite.injective_iff_bijective.mp r'.injective
    let er : Fin r ≃ Fin r := Equiv.ofBijective r' hr'_bij
    have hsub : N.submatrix r' c' = (Binv.submatrix r' id) * (M.submatrix rows c') := by
      ext i j
      simp [N, Matrix.mul_apply]
    have hdet_eq : (N.submatrix r' c').det =
        (Binv.submatrix er id).det * (M.submatrix rows c').det := by
      rw [hsub, Matrix.det_mul]; rfl
    have hBinv_det : Binv.det = B.det := by
      have h1 := congr_arg Matrix.det hBinv_mul
      rw [Matrix.det_mul, Matrix.det_one] at h1
      have h2 : Binv.det * (B.det * B.det) = B.det := by
        calc
          Binv.det * (B.det * B.det) = (Binv.det * B.det) * B.det := by ring
          _ = 1 * B.det := by rw [h1]
          _ = B.det := one_mul _
      rw [hBdet_sq, mul_one] at h2
      exact h2
    have hBinv_er_det : (Binv.submatrix er id).det = Equiv.Perm.sign er * B.det := by
      rw [Matrix.det_permute, hBinv_det]; simp
    have hMdet : (M.submatrix rows c').det ∈ ({-1, 0, 1} : Set ℤ) := hU rows c'
    have hsign : (Equiv.Perm.sign er : ℤ) = 1 ∨ (Equiv.Perm.sign er : ℤ) = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign er) with hs | hs <;> simp [hs]
    have hBd : B.det = 1 ∨ B.det = -1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hBdet_mem
      rcases hBdet_mem with h | h | h
      · exact Or.inr h
      · exact absurd h hdet_ne
      · exact Or.inl h
    rw [hdet_eq, hBinv_er_det]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hMdet ⊢
    rcases hsign with hs | hs <;> rcases hBd with hb | hb <;> rcases hMdet with hm | hm | hm <;>
      simp [hs, hb, hm]
  have hN_tu : ∀ (k : ℕ) (rows' : Fin k ↪ Fin r) (cols' : Fin k ↪ Fin n),
      (N.submatrix rows' cols').det ∈ ({-1, 0, 1} : Set ℤ) := by
    intro k rows' cols'
    by_cases hkr : k ≤ r
    · let S : Finset (Fin r) := Finset.univ.image rows'
      have hScard : S.card = k := by
        rw [Finset.card_image_of_injective _ rows'.injective, Finset.card_univ, Fintype.card_fin]
      have hSccard : Sᶜ.card = r - k := by
        rw [Finset.card_compl, Fintype.card_fin, hScard]
      let ec : Fin (r - k) ≃ ↥Sᶜ := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hScard])).symm
      let rows_c : Fin (r - k) ↪ Fin r := ⟨fun b => (ec b).1, fun a b hab => ec.injective (Subtype.ext hab)⟩
      by_cases hhit : ∃ (a : Fin k) (b : Fin (r - k)), cols' a = cols (rows_c b)
      · obtain ⟨a, b, hab⟩ := hhit
        have hcol0 : ∀ i : Fin k, (N.submatrix rows' cols') i a = 0 := by
          intro i
          simp only [Matrix.submatrix_apply, hab]
          have h1 := congr_fun (congr_fun hN_piv (rows' i)) (rows_c b)
          simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at h1
          rw [h1, if_neg]
          intro heq
          have hmem : rows' i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
          have hnotmem : rows_c b ∉ S := Finset.mem_compl.mp (ec b).2
          exact hnotmem (heq ▸ hmem)
        have hdet0 : (N.submatrix rows' cols').det = 0 :=
          Matrix.det_eq_zero_of_column_eq_zero a hcol0
        simp [hdet0]
      · push Not at hhit
        let rSum : Fin k ⊕ Fin (r - k) → Fin r := Sum.elim rows' rows_c
        have hrSum_inj : Function.Injective rSum := by
          intro x y hxy
          cases x with
          | inl a =>
            cases y with
            | inl b => exact congrArg Sum.inl (rows'.injective hxy)
            | inr b =>
              exfalso
              have hxy' : rows' a = rows_c b := hxy
              have hmem : rows' a ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ a)
              have hnotmem : rows_c b ∉ S := Finset.mem_compl.mp (ec b).2
              exact hnotmem (hxy' ▸ hmem)
          | inr a =>
            cases y with
            | inl b =>
              exfalso
              have hxy' : rows' b = rows_c a := hxy.symm
              have hmem : rows' b ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ b)
              have hnotmem : rows_c a ∉ S := Finset.mem_compl.mp (ec a).2
              exact hnotmem (hxy' ▸ hmem)
            | inr b => exact congrArg Sum.inr (rows_c.injective hxy)
        let cSum : Fin k ⊕ Fin (r - k) → Fin n := Sum.elim cols' (cols ∘ rows_c)
        have hcSum_inj : Function.Injective cSum := by
          intro x y hxy
          cases x with
          | inl a =>
            cases y with
            | inl b => exact congrArg Sum.inl (cols'.injective hxy)
            | inr b => exact absurd hxy (hhit a b)
          | inr a =>
            cases y with
            | inl b => exact absurd hxy.symm (hhit b a)
            | inr b => exact congrArg Sum.inr (rows_c.injective (cols.injective hxy))
        have hblock : N.submatrix rSum cSum =
            Matrix.fromBlocks (N.submatrix rows' cols') 0
              (N.submatrix rows_c cols') 1 := by
          ext x y
          cases x with
          | inl i =>
            cases y with
            | inl j => rfl
            | inr j =>
              simp only [Matrix.submatrix_apply, rSum, cSum, Sum.elim_inl, Sum.elim_inr,
                Function.comp_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
              have h1 := congr_fun (congr_fun hN_piv (rows' i)) (rows_c j)
              simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at h1
              rw [h1, if_neg]
              intro heq
              have hmem : rows' i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
              have hnotmem : rows_c j ∉ S := Finset.mem_compl.mp (ec j).2
              exact hnotmem (heq ▸ hmem)
          | inr i =>
            cases y with
            | inl j => rfl
            | inr j =>
              simp only [Matrix.submatrix_apply, rSum, cSum, Sum.elim_inr, Function.comp_apply,
                Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
              have h1 := congr_fun (congr_fun hN_piv (rows_c i)) (rows_c j)
              simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at h1
              rw [h1]
              by_cases hij : i = j
              · simp [hij]
              · simp [hij, rows_c.injective.ne hij]
        have hdet_block : (N.submatrix rSum cSum).det = (N.submatrix rows' cols').det := by
          rw [hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
        let eSum : Fin r ≃ Fin k ⊕ Fin (r - k) :=
          (Fintype.equivOfCardEq (by simp [Fintype.card_sum]; omega))
        have hdet_eq : (N.submatrix (rSum ∘ eSum) (cSum ∘ eSum)).det = (N.submatrix rSum cSum).det :=
          Matrix.det_submatrix_equiv_self eSum (N.submatrix rSum cSum)
        rw [← hdet_block, ← hdet_eq]
        exact hN_rm ⟨rSum ∘ eSum, hrSum_inj.comp eSum.injective⟩
          ⟨cSum ∘ eSum, hcSum_inj.comp eSum.injective⟩
    · exfalso
      have hcard := Fintype.card_le_of_injective rows' rows'.injective
      simp at hcard
      omega
  exact ⟨N, C, L, cols, hMN, hLC, hN_piv, hN_tu⟩

/-! ## Section 3: Stars-and-bars, 1D log-concavity, and rank ≤ 1 resolution -/

private lemma sum_range_choose_add (p k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), Nat.choose (i + p) p = Nat.choose (k + p + 1) (p + 1) := by
  induction k with
  | zero => simp [Nat.choose_self]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + 1 + p + 1 = (k + p + 1) + 1 := by omega
    have h2 : k + 1 + p = k + p + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (k + p + 1) p, add_comm]

private lemma card_fin_sum_eq (p k : ℕ) (hp : 1 ≤ p) :
    Nat.card {y : Fin p → ℕ // ∑ j, y j = k} = Nat.choose (k + p - 1) (p - 1) := by
  classical
  induction p generalizing k with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right]
      have huniq : ∀ x : {y : Fin 1 → ℕ // ∑ j, y j = k}, x = ⟨fun _ => k, by simp⟩ := by
        intro x
        apply Subtype.ext
        funext j
        fin_cases j
        simpa using x.2
      have hsub : Unique {y : Fin 1 → ℕ // ∑ j, y j = k} :=
        { default := ⟨fun _ => k, by simp⟩, uniq := huniq }
      exact Nat.card_unique
    | succ p =>
      let q := p + 1
      have hq : 1 ≤ q := Nat.succ_pos p
      let S : Finset (Fin (q + 1) → ℕ) :=
        (Fintype.piFinset fun _ : Fin (q + 1) => Finset.range (k + 1)).filter
          fun y => ∑ j, y j = k
      have hSmem : ∀ y : Fin (q + 1) → ℕ, y ∈ S ↔ ∑ j, y j = k := by
        intro y
        simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          and_iff_right_iff_imp]
        intro hsum j
        have hle : y j ≤ ∑ i, y i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      let _ : Fintype {y : Fin (q + 1) → ℕ // ∑ j, y j = k} := Fintype.ofFinset S hSmem
      have hcard_eq : Nat.card {y : Fin (q + 1) → ℕ // ∑ j, y j = k} = S.card := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_of_subtype S hSmem
      rw [hcard_eq]
      let T : ℕ → Finset (Fin (q + 1) → ℕ) := fun t =>
        S.filter fun y => y (Fin.last q) = t
      have hS_biUnion : S = (Finset.range (k + 1)).biUnion T := by
        ext y
        simp only [T, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hy
          have hlast : y (Fin.last q) < k + 1 := by
            have hsum := (hSmem y).mp hy
            have hle : y (Fin.last q) ≤ ∑ i, y i :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
            omega
          exact ⟨y (Fin.last q), hlast, hy, rfl⟩
        · rintro ⟨_, _, hy, _⟩; exact hy
      have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) T := by
        intro t₁ _ t₂ _ hne
        change Disjoint (T t₁) (T t₂)
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
      rw [hS_biUnion, Finset.card_biUnion hdisj]
      have hT_card : ∀ t ∈ Finset.range (k + 1),
          (T t).card = Nat.choose (k - t + q - 1) (q - 1) := by
        intro t ht
        have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        let R : Finset (Fin q → ℕ) :=
          (Fintype.piFinset fun _ : Fin q => Finset.range (k - t + 1)).filter
            fun z => ∑ j, z j = k - t
        have hRmem : ∀ z : Fin q → ℕ, z ∈ R ↔ ∑ j, z j = k - t := by
          intro z
          simp only [R, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
            and_iff_right_iff_imp]
          intro hsum j
          have hle : z j ≤ ∑ i, z i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        let _ : Fintype {z : Fin q → ℕ // ∑ j, z j = k - t} := Fintype.ofFinset R hRmem
        rw [← ih (k - t) hq, Nat.card_eq_fintype_card, Fintype.card_of_subtype R hRmem]
        refine Finset.card_bij (fun y _ => fun j : Fin q => y j.castSucc) ?_ ?_ ?_
        · intro y hy
          obtain ⟨hyS, hylast⟩ := Finset.mem_filter.mp hy
          have hysum : ∑ j, y j = k := (hSmem y).mp hyS
          rw [Fin.sum_univ_castSucc, hylast] at hysum
          exact (hRmem _).mpr (by omega)
        · intro y₁ hy₁ y₂ hy₂ hEq
          have hl1 : y₁ (Fin.last q) = t := (Finset.mem_filter.mp hy₁).2
          have hl2 : y₂ (Fin.last q) = t := (Finset.mem_filter.mp hy₂).2
          funext j
          refine Fin.lastCases ?_ (fun i => congr_fun hEq i) j
          rw [hl1, hl2]
        · intro z hz
          have hzsum : ∑ j, z j = k - t := (hRmem z).mp hz
          let y : Fin (q + 1) → ℕ := Fin.snoc z t
          refine ⟨y, ?_, by funext j; simp [y]⟩
          have hylast : y (Fin.last q) = t := by simp [y]
          have hysum : ∑ j, y j = k := by
            rw [Fin.sum_univ_castSucc, hylast]
            simp only [y, Fin.snoc_castSucc]
            omega
          exact Finset.mem_filter.mpr ⟨(hSmem y).mpr hysum, hylast⟩
      rw [Finset.sum_congr rfl hT_card]
      have hrefl : ∑ t ∈ Finset.range (k + 1), Nat.choose (k - t + q - 1) (q - 1) =
          ∑ i ∈ Finset.range (k + 1), Nat.choose (i + p) p := by
        have h1 : ∀ t ∈ Finset.range (k + 1),
            Nat.choose (k - t + q - 1) (q - 1) = Nat.choose ((k - t) + p) p := by
          intro t _
          have hq1 : q - 1 = p := by omega
          have hq2 : k - t + q - 1 = k - t + p := by omega
          rw [hq1, hq2]
        rw [Finset.sum_congr rfl h1]
        simpa [Nat.succ_sub_succ_eq_sub] using
          (Finset.sum_range_reflect (fun i => Nat.choose (i + p) p) (k + 1))
      rw [hrefl, sum_range_choose_add]
      have hq1 : k + (q + 1) - 1 = k + p + 1 := by omega
      have hq2 : q + 1 - 1 = p + 1 := by omega
      rw [hq1, hq2]

private lemma card_finset_sum_eq {α : Type} [DecidableEq α] (S : Finset α) (k : ℕ) (hS : 1 ≤ S.card) :
    Nat.card {y : ↥S → ℕ // ∑ j, y j = k} = Nat.choose (k + S.card - 1) (S.card - 1) := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  rw [← card_fin_sum_eq S.card k hS]
  refine Nat.card_congr ⟨fun x => ⟨fun i => x.1 (e i), ?_⟩,
    fun z => ⟨fun a => z.1 (e.symm a), ?_⟩, ?_, ?_⟩
  · simpa using (Equiv.sum_comp e x.1).trans x.2
  · simpa using (Equiv.sum_comp e.symm z.1).trans z.2
  · intro x; apply Subtype.ext; funext a; simp
  · intro z; apply Subtype.ext; funext i; simp

private lemma choose_step_identity (p k : ℕ) (hp : 1 ≤ p) :
    Nat.choose (k + 1 + p - 1) (p - 1) * (k + 1) = Nat.choose (k + p - 1) (p - 1) * (k + p) := by
  cases p with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ k + 1 + m by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ k + m by omega)
    have hsub1 : k + 1 + m - m = k + 1 := by omega
    have hsub2 : k + m - m = k := by omega
    rw [hsub1] at h1
    rw [hsub2] at h2
    have hpos : 0 < m.factorial * k.factorial := Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos k)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hf1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hf2 : (k + 1 + m).factorial = (k + m + 1) * (k + m).factorial := by
      have : k + 1 + m = (k + m) + 1 := by omega
      rw [this, Nat.factorial_succ]
    calc
      Nat.choose (k + 1 + m) m * (k + 1) * (m.factorial * k.factorial)
          = Nat.choose (k + 1 + m) m * m.factorial * ((k + 1) * k.factorial) := by ring
      _ = Nat.choose (k + 1 + m) m * m.factorial * (k + 1).factorial := by rw [← hf1]
      _ = (k + 1 + m).factorial := h1
      _ = (k + m + 1) * (k + m).factorial := hf2
      _ = (k + m + 1) * (Nat.choose (k + m) m * m.factorial * k.factorial) := by rw [← h2]
      _ = Nat.choose (k + m) m * (k + (m + 1)) * (m.factorial * k.factorial) := by ring

private lemma choose_log_concave_nat (p : ℕ) (hp : 1 ≤ p) (u v : ℕ) (huv : u ≤ v) :
    Nat.choose (u + p - 1) (p - 1) * Nat.choose (v + 1 + p - 1) (p - 1) ≤
      Nat.choose (u + 1 + p - 1) (p - 1) * Nat.choose (v + p - 1) (p - 1) := by
  have hu := choose_step_identity p u hp
  have hv := choose_step_identity p v hp
  have hpos : 0 < (u + 1) * (v + 1) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have hlhs : Nat.choose (u + p - 1) (p - 1) * Nat.choose (v + 1 + p - 1) (p - 1) * ((u + 1) * (v + 1)) =
      Nat.choose (u + p - 1) (p - 1) * Nat.choose (v + p - 1) (p - 1) * ((v + p) * (u + 1)) := by
    calc
      _ = Nat.choose (u + p - 1) (p - 1) * (Nat.choose (v + 1 + p - 1) (p - 1) * (v + 1)) * (u + 1) := by ring
      _ = Nat.choose (u + p - 1) (p - 1) * (Nat.choose (v + p - 1) (p - 1) * (v + p)) * (u + 1) := by rw [hv]
      _ = _ := by ring
  have hrhs : Nat.choose (u + 1 + p - 1) (p - 1) * Nat.choose (v + p - 1) (p - 1) * ((u + 1) * (v + 1)) =
      Nat.choose (u + p - 1) (p - 1) * Nat.choose (v + p - 1) (p - 1) * ((u + p) * (v + 1)) := by
    calc
      _ = (Nat.choose (u + 1 + p - 1) (p - 1) * (u + 1)) * Nat.choose (v + p - 1) (p - 1) * (v + 1) := by ring
      _ = (Nat.choose (u + p - 1) (p - 1) * (u + p)) * Nat.choose (v + p - 1) (p - 1) * (v + 1) := by rw [hu]
      _ = _ := by ring
  rw [hlhs, hrhs]
  refine Nat.mul_le_mul_left _ ?_
  nlinarith

private lemma choose_log_concave_int (p : ℕ) (hp : 1 ≤ p) (u v : ℤ) (huv : u ≤ v) :
    (if 0 ≤ u then (Nat.choose (u.toNat + p - 1) (p - 1) : ℝ) else 0) *
      (if 0 ≤ v + 1 then (Nat.choose ((v + 1).toNat + p - 1) (p - 1) : ℝ) else 0) ≤
    (if 0 ≤ u + 1 then (Nat.choose ((u + 1).toNat + p - 1) (p - 1) : ℝ) else 0) *
      (if 0 ≤ v then (Nat.choose (v.toNat + p - 1) (p - 1) : ℝ) else 0) := by
  by_cases hu : 0 ≤ u
  · have hv : 0 ≤ v := hu.trans huv
    have hu1 : 0 ≤ u + 1 := by omega
    have hv1 : 0 ≤ v + 1 := by omega
    rw [if_pos hu, if_pos hv1, if_pos hu1, if_pos hv]
    have heu : (u + 1).toNat = u.toNat + 1 := by omega
    have hev : (v + 1).toNat = v.toNat + 1 := by omega
    rw [heu, hev]
    exact_mod_cast choose_log_concave_nat p hp u.toNat v.toNat (by omega)
  · rw [if_neg hu, zero_mul]
    split_ifs <;> positivity

private lemma choose_pos_nat (p k : ℕ) (hp : 1 ≤ p) : 0 < Nat.choose (k + p - 1) (p - 1) :=
  Nat.choose_pos (by omega)

private lemma choose_support_line (p : ℕ) (hp : 1 ≤ p) (b a : ℕ) :
    Real.log (Nat.choose (a + p - 1) (p - 1) : ℝ) ≤
      Real.log (Nat.choose (b + p - 1) (p - 1) : ℝ) +
        (Real.log (Nat.choose (b + 1 + p - 1) (p - 1) : ℝ) -
          Real.log (Nat.choose (b + p - 1) (p - 1) : ℝ)) * ((a : ℝ) - (b : ℝ)) := by
  let h : ℕ → ℝ := fun k => Real.log (Nat.choose (k + p - 1) (p - 1) : ℝ)
  have hstep : ∀ u v : ℕ, u ≤ v → h (v + 1) - h v ≤ h (u + 1) - h u := by
    intro u v huv
    have hpu : (0 : ℝ) < (Nat.choose (u + p - 1) (p - 1) : ℝ) := by exact_mod_cast choose_pos_nat p u hp
    have hpu1 : (0 : ℝ) < (Nat.choose (u + 1 + p - 1) (p - 1) : ℝ) := by exact_mod_cast choose_pos_nat p (u + 1) hp
    have hpv : (0 : ℝ) < (Nat.choose (v + p - 1) (p - 1) : ℝ) := by exact_mod_cast choose_pos_nat p v hp
    have hpv1 : (0 : ℝ) < (Nat.choose (v + 1 + p - 1) (p - 1) : ℝ) := by exact_mod_cast choose_pos_nat p (v + 1) hp
    have hlc : (Nat.choose (u + p - 1) (p - 1) : ℝ) * (Nat.choose (v + 1 + p - 1) (p - 1) : ℝ) ≤
        (Nat.choose (u + 1 + p - 1) (p - 1) : ℝ) * (Nat.choose (v + p - 1) (p - 1) : ℝ) := by
      exact_mod_cast choose_log_concave_nat p hp u v huv
    have hlog := Real.log_le_log (mul_pos hpu hpv1) hlc
    rw [Real.log_mul hpu.ne' hpv1.ne', Real.log_mul hpu1.ne' hpv.ne'] at hlog
    dsimp only [h]; linarith
  change h a ≤ h b + (h (b + 1) - h b) * ((a : ℝ) - (b : ℝ))
  rcases le_total b a with hba | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    clear hba
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hstep b (b + d) (Nat.le_add_right b d)
      have hcast : (((b + (d + 1) : ℕ) : ℝ) - (b : ℝ)) = (((b + d : ℕ) : ℝ) - (b : ℝ)) + 1 := by
        push_cast; ring
      rw [hcast, ← Nat.add_assoc]
      linarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep_rev : h (a + d + 1 + 1) - h (a + d + 1) ≤ h (a + d + 1) - h (a + d) :=
        hstep (a + d) (a + d + 1) (Nat.le_succ _)
      have hcast1 : ((a : ℝ) - ((a + (d + 1) : ℕ) : ℝ)) = ((a : ℝ) - ((a + d : ℕ) : ℝ)) - 1 := by
        push_cast; ring
      have hneg : ((a : ℝ) - ((a + d : ℕ) : ℝ)) ≤ 0 := by push_cast; linarith
      have hmul : (h (a + d + 1) - h (a + d)) * ((a : ℝ) - ((a + d : ℕ) : ℝ)) ≤
          (h (a + d + 1 + 1) - h (a + d + 1)) * ((a : ℝ) - ((a + d : ℕ) : ℝ)) :=
        mul_le_mul_of_nonpos_right hstep_rev hneg
      rw [hcast1, ← Nat.add_assoc]
      linarith

private lemma fiber_infinite_of_ker {r n : ℕ} (N : Matrix (Fin r) (Fin n) ℤ)
    (y₀ : Fin n → ℕ) (hy₀ : y₀ ≠ 0) (hker : N.mulVec (fun j => (y₀ j : ℤ)) = 0)
    (u : Fin r → ℤ) (hne : ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).Nonempty) :
    ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal = ⊤ := by
  obtain ⟨y, hy⟩ := hne
  have hj : ∃ j : Fin n, 0 < y₀ j := by
    by_contra h
    push Not at h
    apply hy₀
    funext j
    exact Nat.eq_zero_of_le_zero (h j)
  obtain ⟨j₀, hj₀⟩ := hj
  let f : ℕ → Fin n → ℕ := fun t j => y j + t * y₀ j
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ ht
    have h1 := congr_fun ht j₀
    simp only [f] at h1
    exact Nat.eq_of_mul_eq_mul_right hj₀ (by omega)
  have hf_mem : ∀ t : ℕ, f t ∈ {y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} := by
    intro t
    change N.mulVec (fun j => ((y j + t * y₀ j : ℕ) : ℤ)) = u
    have hlin : (fun j => ((y j + t * y₀ j : ℕ) : ℤ)) =
        (fun j => (y j : ℤ)) + (t : ℤ) • (fun j => (y₀ j : ℤ)) := by
      funext j; push_cast; simp
    rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul, hy, hker, smul_zero, add_zero]
  have hinf : ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).Infinite :=
    Set.infinite_of_injective_forall_mem hf_inj hf_mem
  rw [hinf.encard_eq]
  rfl

private lemma hasSum_nonneg_linear {r : ℕ} (w : (Fin r → ℤ) → ℝ) (b : Fin r → ℤ)
    (hw : ∀ u, 0 ≤ w u)
    (hmom : ∀ i, HasSum (fun u : Fin r → ℤ => w u * (u i : ℝ)) (b i : ℝ))
    (c : Fin r → ℤ)
    (hpos : ∀ u, 0 < w u → 0 ≤ ∑ i : Fin r, c i * u i) :
    0 ≤ ∑ i : Fin r, c i * b i := by
  have hsum : HasSum (fun u : Fin r → ℤ => ∑ i : Fin r, (c i : ℝ) * (w u * (u i : ℝ)))
      (∑ i : Fin r, (c i : ℝ) * (b i : ℝ)) :=
    hasSum_sum fun i _ => (hmom i).mul_left (c i : ℝ)
  have hnn : ∀ u : Fin r → ℤ, 0 ≤ ∑ i : Fin r, (c i : ℝ) * (w u * (u i : ℝ)) := by
    intro u
    have hrew : ∑ i : Fin r, (c i : ℝ) * (w u * (u i : ℝ)) =
        w u * ((∑ i : Fin r, c i * u i : ℤ) : ℝ) := by
      rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [hrew]
    rcases (hw u).eq_or_lt with h0 | hwu
    · rw [← h0, zero_mul]
    · exact mul_nonneg (hw u) (by exact_mod_cast hpos u hwu)
  have hreal : (0 : ℝ) ≤ ∑ i : Fin r, (c i : ℝ) * (b i : ℝ) := hsum.nonneg hnn
  have hcast : ((∑ i : Fin r, c i * b i : ℤ) : ℝ) = ∑ i : Fin r, (c i : ℝ) * (b i : ℝ) := by
    push_cast; rfl
  rw [← hcast] at hreal
  exact_mod_cast hreal

private lemma rank0_case {n : ℕ} (N : Matrix (Fin 0) (Fin n) ℤ)
    (w : (Fin 0 → ℤ) → ℝ) (b : Fin 0 → ℤ)
    (_hw : ∀ u, 0 ≤ w u) (hsum : HasSum w 1) :
    @ite ℝ≥0∞ (∃ u, 0 < w u ∧
        ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal = 0)
      (Classical.propDecidable _) 0
      (⨆ s : Finset (Fin 0 → ℤ), ∏ u ∈ s, ENNReal.rpow
        (({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal) (w u))
      ≤ ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = b} : Set _).encard.toENNReal := by
  classical
  refine weightedProduct_le_of_finite _ _ _ _ fun _ s => ?_
  have hwb : w b = 1 := by
    have h1 : ∑ u : Fin 0 → ℤ, w u = 1 := (tsum_fintype w).symm.trans hsum.tsum_eq
    have h2 : ∑ u : Fin 0 → ℤ, w u = w b := by
      rw [Finset.sum_eq_single b]
      · intro u _ hub; exact absurd (Subsingleton.elim u b) hub
      · intro hb; exact absurd (Finset.mem_univ b) hb
    linarith
  have hge1 : (1 : ℝ≥0∞) ≤ ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = b} : Set _).encard.toENNReal := by
    have hmem : (0 : Fin n → ℕ) ∈ ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = b} : Set _) :=
      Subsingleton.elim _ _
    have h1 : (1 : ℕ∞) ≤ ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = b} : Set _).encard :=
      Order.one_le_iff_ne_zero.mpr (Set.encard_ne_zero.mpr ⟨0, hmem⟩)
    exact_mod_cast h1
  by_cases hb : b ∈ s
  · have hs_eq : s = {b} := by
      ext u; simp [Subsingleton.elim u b, hb]
    rw [hs_eq, Finset.prod_singleton, hwb]
    exact le_of_eq (ENNReal.rpow_one _)
  · have hs_eq : s = ∅ := by
      ext u; simp only [Finset.notMem_empty, iff_false]
      intro hu; exact hb (Subsingleton.elim u b ▸ hu)
    rw [hs_eq, Finset.prod_empty]
    exact hge1

private lemma rank1_case {n : ℕ} (N : Matrix (Fin 1) (Fin n) ℤ)
    (hpiv : ∃ pivot : Fin 1 ↪ Fin n, N.submatrix id pivot = 1)
    (htu : ∀ (k : ℕ) (rows : Fin k ↪ Fin 1) (cols : Fin k ↪ Fin n),
      (N.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ))
    (w : (Fin 1 → ℤ) → ℝ) (b : Fin 1 → ℤ)
    (hw : ∀ u, 0 ≤ w u) (hsum : HasSum w 1)
    (hmom : ∀ i, HasSum (fun u : Fin 1 → ℤ => w u * (u i : ℝ)) (b i : ℝ)) :
    @ite ℝ≥0∞ (∃ u, 0 < w u ∧
        ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal = 0)
      (Classical.propDecidable _) 0
      (⨆ s : Finset (Fin 1 → ℤ), ∏ u ∈ s, ENNReal.rpow
        (({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal) (w u))
      ≤ ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = b} : Set _).encard.toENNReal := by
  classical
  have hentry : ∀ j : Fin n, N 0 j = -1 ∨ N 0 j = 0 ∨ N 0 j = 1 := by
    intro j
    have h := htu 1 ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
      ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩
    simp only [Matrix.det_fin_one, Matrix.submatrix_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h
    exact h
  obtain ⟨piv, hpiv_eq⟩ := hpiv
  have hj1 : N 0 (piv 0) = 1 := by
    have h := congr_fun (congr_fun hpiv_eq 0) 0
    simpa using h
  refine weightedProduct_le_of_finite _ _ _ _ fun hpos s => ?_
  by_cases hneg : ∃ j : Fin n, N 0 j = -1
  · obtain ⟨jm, hjm⟩ := hneg
    let y₀ : Fin n → ℕ := fun j => (if j = piv 0 then 1 else 0) + (if j = jm then 1 else 0)
    have hne : piv 0 ≠ jm := fun heq => by rw [heq, hjm] at hj1; omega
    have hy₀ : y₀ ≠ 0 := by
      intro h0
      have := congr_fun h0 (piv 0)
      simp [y₀] at this
    have hker : N.mulVec (fun j => (y₀ j : ℤ)) = 0 := by
      ext i; fin_cases i
      simp only [Matrix.mulVec, dotProduct, y₀, Pi.zero_apply, Nat.cast_add, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change N 0 (piv 0) + N 0 jm = 0
      omega
    have hne_b : ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = b} : Set _).Nonempty := by
      by_cases hb0 : 0 ≤ b 0
      · refine ⟨fun j => if j = piv 0 then (b 0).toNat else 0, ?_⟩
        ext i; fin_cases i
        change (∑ j : Fin n, N 0 j * ((if j = piv 0 then (b 0).toNat else 0 : ℕ) : ℤ)) = b 0
        simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hj1, one_mul]
        omega
      · refine ⟨fun j => if j = jm then (-b 0).toNat else 0, ?_⟩
        ext i; fin_cases i
        change (∑ j : Fin n, N 0 j * ((if j = jm then (-b 0).toNat else 0 : ℕ) : ℤ)) = b 0
        simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hjm]
        omega
    rw [fiber_infinite_of_ker N y₀ hy₀ hker b hne_b]
    exact le_top
  · push Not at hneg
    have hnn : ∀ j : Fin n, N 0 j = 0 ∨ N 0 j = 1 := fun j =>
      (hentry j).resolve_left (hneg j)
    have hb_nonneg : 0 ≤ b 0 := by
      have h := hasSum_nonneg_linear w b hw hmom (fun _ => 1) fun u hwu => by
        have hne : ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).Nonempty := by
          by_contra hem
          rw [Set.not_nonempty_iff_eq_empty] at hem
          exact hpos u hwu (by simp [hem])
        obtain ⟨y, hy⟩ := hne
        have hu0 : u 0 = ∑ j : Fin n, N 0 j * (y j : ℤ) := by
          simpa [Matrix.mulVec, dotProduct] using (congr_fun hy 0).symm
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, hu0]
        refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (Int.natCast_nonneg _)
        rcases hnn j with h0 | h1 <;> omega
      simpa using h
    by_cases hzero : ∃ j : Fin n, N 0 j = 0
    · obtain ⟨jz, hjz⟩ := hzero
      let y₀ : Fin n → ℕ := fun j => if j = jz then 1 else 0
      have hy₀ : y₀ ≠ 0 := by
        intro h0; have := congr_fun h0 jz; simp [y₀] at this
      have hker : N.mulVec (fun j => (y₀ j : ℤ)) = 0 := by
        ext i; fin_cases i
        simp [Matrix.mulVec, dotProduct, y₀, hjz]
      have hne_b : ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = b} : Set _).Nonempty := by
        refine ⟨fun j => if j = piv 0 then (b 0).toNat else 0, ?_⟩
        ext i; fin_cases i
        change (∑ j : Fin n, N 0 j * ((if j = piv 0 then (b 0).toNat else 0 : ℕ) : ℤ)) = b 0
        simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hj1, one_mul]
        omega
      rw [fiber_infinite_of_ker N y₀ hy₀ hker b hne_b]
      exact le_top
    · push Not at hzero
      have hall1 : ∀ j : Fin n, N 0 j = 1 := fun j => (hnn j).resolve_left (hzero j)
      have hn_pos : 1 ≤ n := by
        have := (piv 0).isLt; omega
      let c : (Fin 1 → ℤ) → ℕ := fun u =>
        if 0 ≤ u 0 then Nat.choose ((u 0).toNat + n - 1) (n - 1) else 0
      have hfiber_val : ∀ u : Fin 1 → ℤ, 0 ≤ u 0 →
          ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal =
            (c u : ℝ≥0∞) := by
        intro u hu0
        have hset : ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _) =
            {y : Fin n → ℕ | ∑ j, y j = (u 0).toNat} := by
          ext y
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro hy
            have h0 := congr_fun hy 0
            simp only [Matrix.mulVec, dotProduct, hall1, one_mul] at h0
            have hcast : ((∑ j, y j : ℕ) : ℤ) = u 0 := by simpa [Int.cast_sum] using h0
            omega
          · intro hy
            ext i; fin_cases i
            change (∑ j : Fin n, N 0 j * (y j : ℤ)) = u 0
            simp only [hall1, one_mul]
            have hcast : ((∑ j, y j : ℕ) : ℤ) = u 0 := by rw [hy]; omega
            simpa [Int.cast_sum] using hcast
        rw [hset]
        have hfin : ({y : Fin n → ℕ | ∑ j, y j = (u 0).toNat} : Set _).Finite := by
          have hsub : ({y : Fin n → ℕ | ∑ j, y j = (u 0).toNat} : Set _) ⊆
              Set.pi Set.univ fun _ : Fin n => Set.Iio ((u 0).toNat + 1) := by
            intro y hy j _
            have hle : y j ≤ ∑ i, y i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            change y j < (u 0).toNat + 1
            have hy' : ∑ i, y i = (u 0).toNat := hy
            omega
          exact (Set.Finite.pi fun _ => Set.finite_lt_nat _).subset hsub
        rw [hfin.encard_eq_coe, ENat.toENNReal_coe, ← Set.ncard_def, ← Nat.card_coe_set_eq]
        change ((Nat.card {y : Fin n → ℕ // ∑ j, y j = (u 0).toNat} : ℕ) : ℝ≥0∞) = (c u : ℝ≥0∞)
        rw [card_fin_sum_eq n (u 0).toNat hn_pos]
        simp [c, hu0]
      have hpos_nonneg : ∀ u : Fin 1 → ℤ, 0 < w u → 0 ≤ u 0 := by
        intro u hwu
        have hne : ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).Nonempty := by
          by_contra hem
          rw [Set.not_nonempty_iff_eq_empty] at hem
          exact hpos u hwu (by simp [hem])
        obtain ⟨y, hy⟩ := hne
        have h0 := congr_fun hy 0
        simp only [Matrix.mulVec, dotProduct, hall1, one_mul] at h0
        rw [← h0]
        exact Finset.sum_nonneg fun j _ => Int.natCast_nonneg _
      let lam : Fin 1 → ℝ := fun _ =>
        Real.log (Nat.choose ((b 0).toNat + 1 + n - 1) (n - 1) : ℝ) -
          Real.log (Nat.choose ((b 0).toNat + n - 1) (n - 1) : ℝ)
      refine weightedProduct_le_of_support_hyperplane _ w b hw hsum hmom c ?_ ?_ lam ?_ s
      · intro u hwu
        have hu0 := hpos_nonneg u hwu
        exact ⟨hfiber_val u hu0, by simp [c, hu0, choose_pos_nat n _ hn_pos]⟩
      · exact ⟨hfiber_val b hb_nonneg, by simp [c, hb_nonneg, choose_pos_nat n _ hn_pos]⟩
      · intro u hwu
        have hu0 := hpos_nonneg u hwu
        simp only [c, hu0, hb_nonneg, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, lam]
        have hcast_u : ((u 0).toNat : ℝ) = (u 0 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hu0
        have hcast_b : ((b 0).toNat : ℝ) = (b 0 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb_nonneg
        rw [← hcast_u, ← hcast_b]
        exact choose_support_line n hn_pos (b 0).toNat (u 0).toNat

/-! ## Section 4: Rank 2 resolution (`L♮`-concavity + 6-sector hyperplane + `A₂` cone) -/

private lemma lnat_cauchy_binet_1 (p₁ p₂ p₃ : ℕ) (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (_hp₃ : 1 ≤ p₃)
    (a₁ a₂ : ℕ) :
    let f : ℕ → ℕ → ℝ := fun x y =>
      ∑ s ∈ Finset.range (min x y + 1),
        (Nat.choose (x - s + p₁ - 1) (p₁ - 1) : ℝ) *
        (Nat.choose (y - s + p₂ - 1) (p₂ - 1) : ℝ) *
        (Nat.choose (s + p₃ - 1) (p₃ - 1) : ℝ)
    f (a₁ + 1) a₂ * f a₁ (a₂ + 1) ≤ f (a₁ + 1) (a₂ + 1) * f a₁ a₂ := by
  intro f
  let G : ℕ → ℤ → ℝ := fun p z =>
    if 0 ≤ z then (Nat.choose (z.toNat + p - 1) (p - 1) : ℝ) else 0
  let M : ℕ := a₁ + a₂ + 3
  have hf_eq : ∀ x y : ℕ, min x y < M →
      f x y = ∑ s ∈ Finset.range M, G p₁ ((x : ℤ) - s) * G p₂ ((y : ℤ) - s) * G p₃ s := by
    intro x y hxy
    dsimp only [f]
    refine (Finset.sum_congr rfl fun s hs => ?_).trans
      (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hxy)) fun s _ hs => ?_)
    · have hsle : s ≤ min x y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsx : s ≤ x := hsle.trans (min_le_left x y)
      have hsy : s ≤ y := hsle.trans (min_le_right x y)
      have htx : ((x : ℤ) - s).toNat = x - s := by omega
      have hty : ((y : ℤ) - s).toNat = y - s := by omega
      simp [G, hsx, hsy, htx, hty]
    · have hgt : min x y < s := by
        rw [Finset.mem_range] at hs; omega
      rcases lt_or_ge x s with hxs | hxs
      · have hx : ¬ (0 : ℤ) ≤ (x : ℤ) - (s : ℤ) := by omega
        dsimp only [G]; rw [if_neg hx]; ring
      · have hys : y < s := by
          rcases le_total x y with h | h
          · rw [min_eq_left h] at hgt; omega
          · rw [min_eq_right h] at hgt; omega
        have hy : ¬ (0 : ℤ) ≤ (y : ℤ) - (s : ℤ) := by omega
        dsimp only [G]; rw [if_neg hy]; ring
  have h1 := hf_eq (a₁ + 1) (a₂ + 1) (by omega)
  have h2 := hf_eq a₁ a₂ (by omega)
  have h3 := hf_eq (a₁ + 1) a₂ (by omega)
  have h4 := hf_eq a₁ (a₂ + 1) (by omega)
  let A : ℕ → ℝ := fun s => G p₁ ((a₁ : ℤ) + 1 - s)
  let A' : ℕ → ℝ := fun s => G p₁ ((a₁ : ℤ) - s)
  let B : ℕ → ℝ := fun s => G p₂ ((a₂ : ℤ) + 1 - s)
  let B' : ℕ → ℝ := fun s => G p₂ ((a₂ : ℤ) - s)
  let C : ℕ → ℝ := fun s => G p₃ s
  have hdiff : 2 * (f (a₁ + 1) (a₂ + 1) * f a₁ a₂ - f (a₁ + 1) a₂ * f a₁ (a₂ + 1)) =
      ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M,
        C s * C t * (A t * A' s - A s * A' t) * (B t * B' s - B s * B' t) := by
    rw [h1, h2, h3, h4]
    simp only [Nat.cast_add, Nat.cast_one]
    change 2 * ((∑ t ∈ Finset.range M, A t * B t * C t) * (∑ s ∈ Finset.range M, A' s * B' s * C s) -
      (∑ t ∈ Finset.range M, A t * B' t * C t) * (∑ s ∈ Finset.range M, A' s * B s * C s)) = _
    have hexp1 : (∑ t ∈ Finset.range M, A t * B t * C t) * (∑ s ∈ Finset.range M, A' s * B' s * C s) =
        ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M, C s * C t * (A t * A' s * B t * B' s) := by
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hexp2 : (∑ t ∈ Finset.range M, A t * B' t * C t) * (∑ s ∈ Finset.range M, A' s * B s * C s) =
        ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M, C s * C t * (A t * A' s * B' t * B s) := by
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hswap : ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M,
        C s * C t * (A t * A' s * B t * B' s - A t * A' s * B' t * B s) =
      ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M,
        C s * C t * (A s * A' t * B s * B' t - A s * A' t * B' s * B t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    have hcomb : (∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M,
        C s * C t * (A t * A' s * B t * B' s - A t * A' s * B' t * B s)) +
      (∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M,
        C s * C t * (A s * A' t * B s * B' t - A s * A' t * B' s * B t)) =
      ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M,
        C s * C t * (A t * A' s - A s * A' t) * (B t * B' s - B s * B' t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hsub : (∑ t ∈ Finset.range M, A t * B t * C t) * (∑ s ∈ Finset.range M, A' s * B' s * C s) -
        (∑ t ∈ Finset.range M, A t * B' t * C t) * (∑ s ∈ Finset.range M, A' s * B s * C s) =
        ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M,
          C s * C t * (A t * A' s * B t * B' s - A t * A' s * B' t * B s) := by
      rw [hexp1, hexp2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsub, two_mul, ← hcomb, hswap]
  have hnonneg : 0 ≤ ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M,
      C s * C t * (A t * A' s - A s * A' t) * (B t * B' s - B s * B' t) := by
    refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => ?_
    have hCs : 0 ≤ C s := by simp only [C, G, Int.natCast_nonneg, ↓reduceIte]; positivity
    have hCt : 0 ≤ C t := by simp only [C, G, Int.natCast_nonneg, ↓reduceIte]; positivity
    have hstepA : ∀ u v : ℕ, u ≤ v → A u * A' v ≤ A v * A' u := by
      intro u v huv
      have h := choose_log_concave_int p₁ hp₁ ((a₁ : ℤ) - v) ((a₁ : ℤ) - u) (by omega)
      have he1 : (a₁ : ℤ) - u + 1 = (a₁ : ℤ) + 1 - u := by omega
      have he2 : (a₁ : ℤ) - v + 1 = (a₁ : ℤ) + 1 - v := by omega
      rw [he1, he2] at h
      dsimp only [A, A', G]; linarith
    have hstepB : ∀ u v : ℕ, u ≤ v → B u * B' v ≤ B v * B' u := by
      intro u v huv
      have h := choose_log_concave_int p₂ hp₂ ((a₂ : ℤ) - v) ((a₂ : ℤ) - u) (by omega)
      have he1 : (a₂ : ℤ) - u + 1 = (a₂ : ℤ) + 1 - u := by omega
      have he2 : (a₂ : ℤ) - v + 1 = (a₂ : ℤ) + 1 - v := by omega
      rw [he1, he2] at h
      dsimp only [B, B', G]; linarith
    rcases le_total s t with hst | hts
    · have hA : 0 ≤ A t * A' s - A s * A' t := sub_nonneg.mpr (hstepA s t hst)
      have hB : 0 ≤ B t * B' s - B s * B' t := sub_nonneg.mpr (hstepB s t hst)
      exact mul_nonneg (mul_nonneg (mul_nonneg hCs hCt) hA) hB
    · have hA : A t * A' s - A s * A' t ≤ 0 := sub_nonpos.mpr (hstepA t s hts)
      have hB : B t * B' s - B s * B' t ≤ 0 := sub_nonpos.mpr (hstepB t s hts)
      have hAB : 0 ≤ (A t * A' s - A s * A' t) * (B t * B' s - B s * B' t) :=
        mul_nonneg_of_nonpos_of_nonpos hA hB
      have hrew : C s * C t * (A t * A' s - A s * A' t) * (B t * B' s - B s * B' t) =
          (C s * C t) * ((A t * A' s - A s * A' t) * (B t * B' s - B s * B' t)) := by ring
      rw [hrew]
      exact mul_nonneg (mul_nonneg hCs hCt) hAB
  linarith

private lemma lnat_cauchy_binet_2 (p₁ p₂ p₃ : ℕ) (hp₁ : 1 ≤ p₁) (_hp₂ : 1 ≤ p₂) (hp₃ : 1 ≤ p₃)
    (a₁ a₂ : ℕ) :
    let f : ℕ → ℕ → ℝ := fun x y =>
      ∑ s ∈ Finset.range (min x y + 1),
        (Nat.choose (x - s + p₁ - 1) (p₁ - 1) : ℝ) *
        (Nat.choose (y - s + p₂ - 1) (p₂ - 1) : ℝ) *
        (Nat.choose (s + p₃ - 1) (p₃ - 1) : ℝ)
    f (a₁ + 2) (a₂ + 1) * f a₁ a₂ ≤ f (a₁ + 1) (a₂ + 1) * f (a₁ + 1) a₂ := by
  intro f
  let G : ℕ → ℤ → ℝ := fun p z =>
    if 0 ≤ z then (Nat.choose (z.toNat + p - 1) (p - 1) : ℝ) else 0
  let M : ℤ := (a₁ : ℤ) + (a₂ : ℤ) + 3
  let I : Finset ℤ := Finset.Icc (-1 : ℤ) M
  have hf_eq : ∀ x y : ℕ, ((min x y : ℕ) : ℤ) < M →
      f x y = ∑ t ∈ I, G p₁ ((x : ℤ) - t) * G p₂ ((y : ℤ) - t) * G p₃ t := by
    intro x y hxy
    dsimp only [f]
    have hnat : (∑ s ∈ Finset.range (min x y + 1),
        (Nat.choose (x - s + p₁ - 1) (p₁ - 1) : ℝ) *
        (Nat.choose (y - s + p₂ - 1) (p₂ - 1) : ℝ) *
        (Nat.choose (s + p₃ - 1) (p₃ - 1) : ℝ)) =
      ∑ t ∈ (Finset.range (min x y + 1)).image (fun s : ℕ => (s : ℤ)),
        G p₁ ((x : ℤ) - t) * G p₂ ((y : ℤ) - t) * G p₃ t := by
      symm
      rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsle : s ≤ min x y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsx : s ≤ x := hsle.trans (min_le_left x y)
      have hsy : s ≤ y := hsle.trans (min_le_right x y)
      have htx : ((x : ℤ) - s).toNat = x - s := by omega
      have hty : ((y : ℤ) - s).toNat = y - s := by omega
      simp [G, hsx, hsy, htx, hty]
    rw [hnat]
    refine Finset.sum_subset ?_ ?_
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      have hsle : s ≤ min x y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t _ ht
      by_cases ht0 : 0 ≤ t
      · have hgt : ((min x y : ℕ) : ℤ) < t := by
          by_contra hle
          apply ht
          refine Finset.mem_image.mpr ⟨t.toNat, Finset.mem_range.mpr (by omega), by omega⟩
        rcases lt_or_ge (x : ℤ) t with hxt | hxt
        · have hx : ¬ (0 : ℤ) ≤ (x : ℤ) - t := by omega
          dsimp only [G]; rw [if_neg hx]; ring
        · have hyt : (y : ℤ) < t := by
            rcases le_total x y with h | h
            · rw [min_eq_left h] at hgt; omega
            · rw [min_eq_right h] at hgt; omega
          have hy : ¬ (0 : ℤ) ≤ (y : ℤ) - t := by omega
          dsimp only [G]; rw [if_neg hy]; ring
      · dsimp only [G]; rw [if_neg ht0]; ring
  have hf_shift : ∀ x y : ℕ, ((min (x + 1) (y + 1) : ℕ) : ℤ) ≤ M →
      f (x + 1) (y + 1) = ∑ t ∈ I, G p₁ ((x : ℤ) - t) * G p₂ ((y : ℤ) - t) * G p₃ (t + 1) := by
    intro x y hxy
    dsimp only [f]
    have hnat : (∑ s ∈ Finset.range (min (x + 1) (y + 1) + 1),
        (Nat.choose (x + 1 - s + p₁ - 1) (p₁ - 1) : ℝ) *
        (Nat.choose (y + 1 - s + p₂ - 1) (p₂ - 1) : ℝ) *
        (Nat.choose (s + p₃ - 1) (p₃ - 1) : ℝ)) =
      ∑ t ∈ (Finset.range (min (x + 1) (y + 1) + 1)).image (fun s : ℕ => (s : ℤ) - 1),
        G p₁ ((x : ℤ) - t) * G p₂ ((y : ℤ) - t) * G p₃ (t + 1) := by
      symm
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsle : s ≤ min (x + 1) (y + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsx : s ≤ x + 1 := hsle.trans (min_le_left _ _)
      have hsy : s ≤ y + 1 := hsle.trans (min_le_right _ _)
      have hx : (0 : ℤ) ≤ (x : ℤ) - ((s : ℤ) - 1) := by omega
      have hy : (0 : ℤ) ≤ (y : ℤ) - ((s : ℤ) - 1) := by omega
      have hz : (0 : ℤ) ≤ ((s : ℤ) - 1) + 1 := by omega
      have htx : ((x : ℤ) - ((s : ℤ) - 1)).toNat = x + 1 - s := by omega
      have hty : ((y : ℤ) - ((s : ℤ) - 1)).toNat = y + 1 - s := by omega
      have htz : (((s : ℤ) - 1) + 1).toNat = s := by omega
      dsimp only [G]
      rw [if_pos hx, if_pos hy, if_pos hz, htx, hty, htz]
    rw [hnat]
    refine Finset.sum_subset ?_ ?_
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      have hsle : s ≤ min (x + 1) (y + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t htI ht
      have htge : -1 ≤ t := (Finset.mem_Icc.mp htI).1
      have hgt : ((min (x + 1) (y + 1) : ℕ) : ℤ) < t + 1 := by
        by_contra hle
        apply ht
        refine Finset.mem_image.mpr ⟨(t + 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      rcases lt_or_ge ((x : ℤ) + 1) (t + 1) with hxt | hxt
      · have hx : ¬ (0 : ℤ) ≤ (x : ℤ) - t := by omega
        dsimp only [G]; rw [if_neg hx]; ring
      · have hyt : (y : ℤ) + 1 < t + 1 := by
          rcases le_total (x + 1) (y + 1) with h | h
          · rw [min_eq_left h] at hgt; omega
          · rw [min_eq_right h] at hgt; omega
        have hy : ¬ (0 : ℤ) ≤ (y : ℤ) - t := by omega
        dsimp only [G]; rw [if_neg hy]; ring
  have h1 := hf_shift a₁ a₂ (by have := min_le_left (a₁ + 1) (a₂ + 1); omega)
  have h2 := hf_eq (a₁ + 1) a₂ (by have := min_le_left (a₁ + 1) a₂; omega)
  have h3 := hf_shift (a₁ + 1) a₂ (by have := min_le_left (a₁ + 2) (a₂ + 1); omega)
  have h4 := hf_eq a₁ a₂ (by have := min_le_left a₁ a₂; omega)
  let A : ℤ → ℝ := fun t => G p₁ ((a₁ : ℤ) + 1 - t)
  let A' : ℤ → ℝ := fun t => G p₁ ((a₁ : ℤ) - t)
  let B : ℤ → ℝ := fun t => G p₂ ((a₂ : ℤ) - t)
  let C : ℤ → ℝ := fun t => G p₃ (t + 1)
  let C' : ℤ → ℝ := fun t => G p₃ t
  have hdiff : 2 * (f (a₁ + 1) (a₂ + 1) * f (a₁ + 1) a₂ - f (a₁ + 2) (a₂ + 1) * f a₁ a₂) =
      ∑ s ∈ I, ∑ t ∈ I,
        B s * B t * (A s * A' t - A t * A' s) * (C' s * C t - C' t * C s) := by
    rw [h1, h2, h3, h4]
    simp only [Nat.cast_add, Nat.cast_one]
    change 2 * ((∑ t ∈ I, A' t * B t * C t) * (∑ s ∈ I, A s * B s * C' s) -
      (∑ t ∈ I, A t * B t * C t) * (∑ s ∈ I, A' s * B s * C' s)) = _
    have hexp1 : (∑ t ∈ I, A' t * B t * C t) * (∑ s ∈ I, A s * B s * C' s) =
        ∑ s ∈ I, ∑ t ∈ I, B s * B t * (A s * A' t * C' s * C t) := by
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hexp2 : (∑ t ∈ I, A t * B t * C t) * (∑ s ∈ I, A' s * B s * C' s) =
        ∑ s ∈ I, ∑ t ∈ I, B s * B t * (A t * A' s * C' s * C t) := by
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hswap : ∑ s ∈ I, ∑ t ∈ I,
        B s * B t * (A s * A' t * C' s * C t - A t * A' s * C' s * C t) =
      ∑ s ∈ I, ∑ t ∈ I,
        B s * B t * (A t * A' s * C' t * C s - A s * A' t * C' t * C s) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    have hcomb : (∑ s ∈ I, ∑ t ∈ I,
        B s * B t * (A s * A' t * C' s * C t - A t * A' s * C' s * C t)) +
      (∑ s ∈ I, ∑ t ∈ I,
        B s * B t * (A t * A' s * C' t * C s - A s * A' t * C' t * C s)) =
      ∑ s ∈ I, ∑ t ∈ I,
        B s * B t * (A s * A' t - A t * A' s) * (C' s * C t - C' t * C s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hsub : (∑ t ∈ I, A' t * B t * C t) * (∑ s ∈ I, A s * B s * C' s) -
        (∑ t ∈ I, A t * B t * C t) * (∑ s ∈ I, A' s * B s * C' s) =
        ∑ s ∈ I, ∑ t ∈ I,
          B s * B t * (A s * A' t * C' s * C t - A t * A' s * C' s * C t) := by
      rw [hexp1, hexp2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsub, two_mul, ← hcomb, hswap]
  have hnonneg : 0 ≤ ∑ s ∈ I, ∑ t ∈ I,
      B s * B t * (A s * A' t - A t * A' s) * (C' s * C t - C' t * C s) := by
    refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => ?_
    have hBs : 0 ≤ B s := by dsimp [B, G]; split_ifs <;> positivity
    have hBt : 0 ≤ B t := by dsimp [B, G]; split_ifs <;> positivity
    have hstepA : ∀ u v : ℤ, u ≤ v → A u * A' v ≤ A v * A' u := by
      intro u v huv
      have h := choose_log_concave_int p₁ hp₁ ((a₁ : ℤ) - v) ((a₁ : ℤ) - u) (by omega)
      have he1 : (a₁ : ℤ) - u + 1 = (a₁ : ℤ) + 1 - u := by omega
      have he2 : (a₁ : ℤ) - v + 1 = (a₁ : ℤ) + 1 - v := by omega
      rw [he1, he2] at h
      dsimp only [A, A', G]; linarith
    have hstepC : ∀ u v : ℤ, u ≤ v → C' u * C v ≤ C' v * C u := by
      intro u v huv
      have h := choose_log_concave_int p₃ hp₃ u v huv
      dsimp only [C, C', G]; linarith
    rcases le_total s t with hst | hts
    · have hA : A s * A' t - A t * A' s ≤ 0 := sub_nonpos.mpr (hstepA s t hst)
      have hC : C' s * C t - C' t * C s ≤ 0 := sub_nonpos.mpr (hstepC s t hst)
      have hAC : 0 ≤ (A s * A' t - A t * A' s) * (C' s * C t - C' t * C s) :=
        mul_nonneg_of_nonpos_of_nonpos hA hC
      have hrew : B s * B t * (A s * A' t - A t * A' s) * (C' s * C t - C' t * C s) =
          (B s * B t) * ((A s * A' t - A t * A' s) * (C' s * C t - C' t * C s)) := by ring
      rw [hrew]
      exact mul_nonneg (mul_nonneg hBs hBt) hAC
    · have hA : 0 ≤ A s * A' t - A t * A' s := sub_nonneg.mpr (hstepA t s hts)
      have hC : 0 ≤ C' s * C t - C' t * C s := sub_nonneg.mpr (hstepC t s hts)
      exact mul_nonneg (mul_nonneg (mul_nonneg hBs hBt) hA) hC
  linarith

private lemma lnat_cauchy_binet_3 (p₁ p₂ p₃ : ℕ) (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₃ : 1 ≤ p₃)
    (a₁ a₂ : ℕ) :
    let f : ℕ → ℕ → ℝ := fun x y =>
      ∑ s ∈ Finset.range (min x y + 1),
        (Nat.choose (x - s + p₁ - 1) (p₁ - 1) : ℝ) *
        (Nat.choose (y - s + p₂ - 1) (p₂ - 1) : ℝ) *
        (Nat.choose (s + p₃ - 1) (p₃ - 1) : ℝ)
    f (a₁ + 1) (a₂ + 2) * f a₁ a₂ ≤ f (a₁ + 1) (a₂ + 1) * f a₁ (a₂ + 1) := by
  intro f
  have h := lnat_cauchy_binet_2 p₂ p₁ p₃ hp₂ hp₁ hp₃ a₂ a₁
  have hswap : ∀ x y : ℕ,
      (∑ s ∈ Finset.range (min y x + 1),
        (Nat.choose (y - s + p₂ - 1) (p₂ - 1) : ℝ) *
        (Nat.choose (x - s + p₁ - 1) (p₁ - 1) : ℝ) *
        (Nat.choose (s + p₃ - 1) (p₃ - 1) : ℝ)) = f x y := by
    intro x y
    dsimp only [f]
    rw [min_comm]
    refine Finset.sum_congr rfl fun s _ => by ring
  simpa only [hswap] using h

private lemma lnat_support_hyperplane (h : ℕ → ℕ → ℝ)
    (h1 : ∀ x y, h (x + 1) y + h x (y + 1) ≤ h (x + 1) (y + 1) + h x y)
    (h2 : ∀ x y, h (x + 2) (y + 1) + h x y ≤ h (x + 1) (y + 1) + h (x + 1) y)
    (h3 : ∀ x y, h (x + 1) (y + 2) + h x y ≤ h (x + 1) (y + 1) + h x (y + 1))
    (b₁ b₂ a₁ a₂ : ℕ) :
    h a₁ a₂ ≤ h b₁ b₂ +
      (h (b₁ + 1) (b₂ + 1) - h b₁ (b₂ + 1)) * ((a₁ : ℝ) - (b₁ : ℝ)) +
      (h b₁ (b₂ + 1) - h b₁ b₂) * ((a₂ : ℝ) - (b₂ : ℝ)) := by
  let d₁ : ℕ → ℕ → ℝ := fun x y => h (x + 1) y - h x y
  let d₂ : ℕ → ℕ → ℝ := fun x y => h x (y + 1) - h x y
  let d₁₂ : ℕ → ℕ → ℝ := fun x y => h (x + 1) (y + 1) - h x y
  have hd1_y : ∀ x y, d₁ x y ≤ d₁ x (y + 1) := fun x y => by dsimp [d₁]; linarith [h1 x y]
  have hd2_x : ∀ x y, d₂ x y ≤ d₂ (x + 1) y := fun x y => by dsimp [d₂]; linarith [h1 x y]
  have hd1_diag : ∀ x y, d₁ (x + 1) (y + 1) ≤ d₁ x y := fun x y => by dsimp [d₁]; linarith [h2 x y]
  have hd2_diag : ∀ x y, d₂ (x + 1) (y + 1) ≤ d₂ x y := fun x y => by dsimp [d₂]; linarith [h3 x y]
  have hd1_x : ∀ x y, d₁ (x + 1) y ≤ d₁ x y := fun x y => (hd1_y (x + 1) y).trans (hd1_diag x y)
  have hd2_y : ∀ x y, d₂ x (y + 1) ≤ d₂ x y := fun x y => (hd2_x x (y + 1)).trans (hd2_diag x y)
  have hd12_diag : ∀ x y, d₁₂ (x + 1) (y + 1) ≤ d₁₂ x y := fun x y => by
    have heq : ∀ u v, d₁₂ u v = d₁ u (v + 1) + d₂ u v := fun u v => by dsimp [d₁₂, d₁, d₂]; ring
    rw [heq, heq]
    linarith [hd1_diag x (y + 1), hd2_diag x y]
  -- Iterated monotonicity lemmas
  have hd1_y_le : ∀ x y₁ y₂, y₁ ≤ y₂ → d₁ x y₁ ≤ d₁ x y₂ := by
    intro x y₁ y₂ hy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hy
    clear hy
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (hd1_y x (y₁ + k))
  have hd2_x_le : ∀ x₁ x₂ y, x₁ ≤ x₂ → d₂ x₁ y ≤ d₂ x₂ y := by
    intro x₁ x₂ y hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
    clear hx
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (hd2_x (x₁ + k) y)
  have hd1_x_le : ∀ x₁ x₂ y, x₁ ≤ x₂ → d₁ x₂ y ≤ d₁ x₁ y := by
    intro x₁ x₂ y hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
    clear hx
    induction k with
    | zero => simp
    | succ k ih => exact (hd1_x (x₁ + k) y).trans ih
  have hd2_y_le : ∀ x y₁ y₂, y₁ ≤ y₂ → d₂ x y₂ ≤ d₂ x y₁ := by
    intro x y₁ y₂ hy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hy
    clear hy
    induction k with
    | zero => simp
    | succ k ih => exact (hd2_y x (y₁ + k)).trans ih
  have hd1_diag_k : ∀ x y k, d₁ (x + k) (y + k) ≤ d₁ x y := by
    intro x y k
    induction k with
    | zero => simp
    | succ k ih => exact (hd1_diag (x + k) (y + k)).trans ih
  have hd2_diag_k : ∀ x y k, d₂ (x + k) (y + k) ≤ d₂ x y := by
    intro x y k
    induction k with
    | zero => simp
    | succ k ih => exact (hd2_diag (x + k) (y + k)).trans ih
  have hd12_diag_k : ∀ x y k, d₁₂ (x + k) (y + k) ≤ d₁₂ x y := by
    intro x y k
    induction k with
    | zero => simp
    | succ k ih => exact (hd12_diag (x + k) (y + k)).trans ih
  -- Telescoping along horizontal, vertical, and diagonal paths
  have htel_x_up : ∀ x y k c, (∀ j < k, d₁ (x + j) y ≤ c) → h (x + k) y - h x y ≤ c * k := by
    intro x y k c hc
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih fun j hj => hc j (Nat.lt_succ_of_lt hj)
      have h2 : h (x + k + 1) y - h (x + k) y ≤ c := hc k (Nat.lt_succ_self k)
      rw [← Nat.add_assoc]; push_cast; linarith
  have htel_x_dn : ∀ x y k c, (∀ j < k, c ≤ d₁ (x + j) y) → c * k ≤ h (x + k) y - h x y := by
    intro x y k c hc
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih fun j hj => hc j (Nat.lt_succ_of_lt hj)
      have h2 : c ≤ h (x + k + 1) y - h (x + k) y := hc k (Nat.lt_succ_self k)
      rw [← Nat.add_assoc]; push_cast; linarith
  have htel_y_up : ∀ x y k c, (∀ j < k, d₂ x (y + j) ≤ c) → h x (y + k) - h x y ≤ c * k := by
    intro x y k c hc
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih fun j hj => hc j (Nat.lt_succ_of_lt hj)
      have h2 : h x (y + k + 1) - h x (y + k) ≤ c := hc k (Nat.lt_succ_self k)
      rw [← Nat.add_assoc]; push_cast; linarith
  have htel_y_dn : ∀ x y k c, (∀ j < k, c ≤ d₂ x (y + j)) → c * k ≤ h x (y + k) - h x y := by
    intro x y k c hc
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih fun j hj => hc j (Nat.lt_succ_of_lt hj)
      have h2 : c ≤ h x (y + k + 1) - h x (y + k) := hc k (Nat.lt_succ_self k)
      rw [← Nat.add_assoc]; push_cast; linarith
  have htel_diag_up : ∀ x y k c, (∀ j < k, d₁₂ (x + j) (y + j) ≤ c) →
      h (x + k) (y + k) - h x y ≤ c * k := by
    intro x y k c hc
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih fun j hj => hc j (Nat.lt_succ_of_lt hj)
      have h2 : h (x + k + 1) (y + k + 1) - h (x + k) (y + k) ≤ c := hc k (Nat.lt_succ_self k)
      rw [← Nat.add_assoc, ← Nat.add_assoc]; push_cast; linarith
  have htel_diag_dn : ∀ x y k c, (∀ j < k, c ≤ d₁₂ (x + j) (y + j)) →
      c * k ≤ h (x + k) (y + k) - h x y := by
    intro x y k c hc
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih fun j hj => hc j (Nat.lt_succ_of_lt hj)
      have h2 : c ≤ h (x + k + 1) (y + k + 1) - h (x + k) (y + k) := hc k (Nat.lt_succ_self k)
      rw [← Nat.add_assoc, ← Nat.add_assoc]; push_cast; linarith
  let lam1 : ℝ := d₁ b₁ (b₂ + 1)
  let lam2 : ℝ := d₂ b₁ b₂
  have hlam12 : lam1 + lam2 = d₁₂ b₁ b₂ := by dsimp [lam1, lam2, d₁, d₂, d₁₂]; ring
  change h a₁ a₂ ≤ h b₁ b₂ + lam1 * ((a₁ : ℝ) - (b₁ : ℝ)) + lam2 * ((a₂ : ℝ) - (b₂ : ℝ))
  -- 6-sector case split!
  rcases le_total b₁ a₁ with h1le | h1ge <;> rcases le_total b₂ a₂ with h2le | h2ge
  · -- Quadrant (+, +): split by a₁ - b₁ vs a₂ - b₂
    rcases le_total (a₁ - b₁) (a₂ - b₂) with hd | hd
    · -- Sector 1: diag (a₁ - b₁) then up (a₂ - b₂ - (a₁ - b₁))
      set k := a₁ - b₁
      set l := (a₂ - b₂) - k
      have ha1 : a₁ = b₁ + k := by omega
      have ha2 : a₂ = (b₂ + k) + l := by omega
      have hdiag := htel_diag_up b₁ b₂ k (lam1 + lam2) fun j _ => by
        rw [hlam12]; exact hd12_diag_k b₁ b₂ j
      have hver := htel_y_up (b₁ + k) (b₂ + k) l lam2 fun j _ =>
        (hd2_y_le (b₁ + k) (b₂ + k) (b₂ + k + j) (Nat.le_add_right _ _)).trans (hd2_diag_k b₁ b₂ k)
      rw [ha1, ha2]
      have hcast1 : (((b₁ + k : ℕ) : ℝ) - (b₁ : ℝ)) = (k : ℝ) := by push_cast; ring
      have hcast2 : ((((b₂ + k) + l : ℕ) : ℝ) - (b₂ : ℝ)) = (k : ℝ) + (l : ℝ) := by push_cast; ring
      rw [hcast1, hcast2]; linarith
    · -- Sector 2: diag (a₂ - b₂) then right (a₁ - b₁ - (a₂ - b₂))
      set k := a₂ - b₂
      set l := (a₁ - b₁) - k
      have ha1 : a₁ = (b₁ + k) + l := by omega
      have ha2 : a₂ = b₂ + k := by omega
      have hdiag := htel_diag_up b₁ b₂ k (lam1 + lam2) fun j _ => by
        rw [hlam12]; exact hd12_diag_k b₁ b₂ j
      have hhor := htel_x_up (b₁ + k) (b₂ + k) l lam1 fun j _ =>
        ((hd1_x_le (b₁ + k) (b₁ + k + j) (b₂ + k) (Nat.le_add_right _ _)).trans
          (hd1_diag_k b₁ b₂ k)).trans (hd1_y b₁ b₂)
      rw [ha1, ha2]
      have hcast1 : ((((b₁ + k) + l : ℕ) : ℝ) - (b₁ : ℝ)) = (k : ℝ) + (l : ℝ) := by push_cast; ring
      have hcast2 : (((b₂ + k : ℕ) : ℝ) - (b₂ : ℝ)) = (k : ℝ) := by push_cast; ring
      rw [hcast1, hcast2]; linarith
  · -- Sector 4: (+, -): right (a₁ - b₁) then down (b₂ - a₂)
    set k := a₁ - b₁
    set l := b₂ - a₂
    have ha1 : a₁ = b₁ + k := by omega
    have hb2 : b₂ = a₂ + l := by omega
    have hhor := htel_x_up b₁ b₂ k lam1 fun j _ =>
      (hd1_x_le b₁ (b₁ + j) b₂ (Nat.le_add_right _ _)).trans (hd1_y b₁ b₂)
    have hver := htel_y_dn (b₁ + k) a₂ l lam2 fun j hj =>
      (hd2_y_le b₁ (a₂ + j) b₂ (by omega)).trans (hd2_x_le b₁ (b₁ + k) (a₂ + j) (Nat.le_add_right _ _))
    rw [ha1]
    have hcast1 : (((b₁ + k : ℕ) : ℝ) - (b₁ : ℝ)) = (k : ℝ) := by push_cast; ring
    have hcast2 : ((a₂ : ℝ) - (b₂ : ℝ)) = -(l : ℝ) := by rw [hb2]; push_cast; ring
    rw [hcast1, hcast2]; rw [← hb2] at hver; linarith
  · -- Sector 3: (-, +): up (a₂ - b₂) then left (b₁ - a₁)
    set k := a₂ - b₂
    set l := b₁ - a₁
    have hb1 : b₁ = a₁ + l := by omega
    have ha2 : a₂ = b₂ + k := by omega
    have hver := htel_y_up b₁ b₂ k lam2 fun j _ =>
      hd2_y_le b₁ b₂ (b₂ + j) (Nat.le_add_right _ _)
    have hhor := htel_x_dn a₁ (b₂ + k) l lam1 fun j hj => by
      have hlt : a₁ + j + 1 ≤ b₁ := by omega
      calc
        lam1 = d₁ b₁ (b₂ + 1) := rfl
        _ ≤ d₁ (a₁ + j + 1) (b₂ + 1) := hd1_x_le (a₁ + j + 1) b₁ (b₂ + 1) hlt
        _ ≤ d₁ (a₁ + j) b₂ := hd1_diag (a₁ + j) b₂
        _ ≤ d₁ (a₁ + j) (b₂ + k) := hd1_y_le (a₁ + j) b₂ (b₂ + k) (Nat.le_add_right _ _)
    rw [ha2]
    have hcast1 : ((a₁ : ℝ) - (b₁ : ℝ)) = -(l : ℝ) := by rw [hb1]; push_cast; ring
    have hcast2 : (((b₂ + k : ℕ) : ℝ) - (b₂ : ℝ)) = (k : ℝ) := by push_cast; ring
    rw [hcast1, hcast2]; rw [← hb1] at hhor; linarith
  · -- Quadrant (-, -): split by b₁ - a₁ vs b₂ - a₂
    rcases le_total (b₁ - a₁) (b₂ - a₂) with hd | hd
    · -- Sector 5: down-diag (b₁ - a₁) then down (b₂ - a₂ - (b₁ - a₁))
      set k := b₁ - a₁
      set l := (b₂ - a₂) - k
      have hb1 : b₁ = a₁ + k := by omega
      have hb2 : b₂ = (a₂ + l) + k := by omega
      have hdiag := htel_diag_dn a₁ (a₂ + l) k (lam1 + lam2) fun j hj => by
        rw [hlam12]
        have hstep1 : b₁ = (a₁ + j) + (k - j) := by omega
        have hstep2 : b₂ = ((a₂ + l) + j) + (k - j) := by omega
        rw [hstep1, hstep2]
        exact hd12_diag_k (a₁ + j) ((a₂ + l) + j) (k - j)
      have hver := htel_y_dn a₁ a₂ l lam2 fun j hj => by
        have hstep : d₂ (a₁ + k) (a₂ + l + k) ≤ d₂ a₁ (a₂ + l) := hd2_diag_k a₁ (a₂ + l) k
        have hmon : d₂ a₁ (a₂ + l) ≤ d₂ a₁ (a₂ + j) := hd2_y_le a₁ (a₂ + j) (a₂ + l) (by omega)
        change d₂ b₁ b₂ ≤ d₂ a₁ (a₂ + j)
        rw [hb1, hb2]
        exact hstep.trans hmon
      have hcast1 : ((a₁ : ℝ) - (b₁ : ℝ)) = -(k : ℝ) := by rw [hb1]; push_cast; ring
      have hcast2 : ((a₂ : ℝ) - (b₂ : ℝ)) = -((k : ℝ) + (l : ℝ)) := by rw [hb2]; push_cast; ring
      rw [hcast1, hcast2]; rw [← hb1, ← hb2] at hdiag; linarith
    · -- Sector 6: down-diag (b₂ - a₂) then left (b₁ - a₁ - (b₂ - a₂))
      set k := b₂ - a₂
      set l := (b₁ - a₁) - k
      have hb1 : b₁ = (a₁ + l) + k := by omega
      have hb2 : b₂ = a₂ + k := by omega
      have hdiag := htel_diag_dn (a₁ + l) a₂ k (lam1 + lam2) fun j hj => by
        rw [hlam12]
        have hstep1 : b₁ = ((a₁ + l) + j) + (k - j) := by omega
        have hstep2 : b₂ = (a₂ + j) + (k - j) := by omega
        rw [hstep1, hstep2]
        exact hd12_diag_k ((a₁ + l) + j) (a₂ + j) (k - j)
      have hhor := htel_x_dn a₁ a₂ l lam1 fun j hj => by
        have hle1 : a₁ + j + 1 ≤ a₁ + l := by omega
        calc
          lam1 = d₁ ((a₁ + l) + k) (a₂ + k + 1) := by dsimp [lam1]; rw [hb1, hb2]
          _ = d₁ ((a₁ + l) + k) ((a₂ + 1) + k) := by congr 1; omega
          _ ≤ d₁ (a₁ + l) (a₂ + 1) := hd1_diag_k (a₁ + l) (a₂ + 1) k
          _ ≤ d₁ (a₁ + j + 1) (a₂ + 1) := hd1_x_le (a₁ + j + 1) (a₁ + l) (a₂ + 1) hle1
          _ ≤ d₁ (a₁ + j) a₂ := hd1_diag (a₁ + j) a₂
      have hcast1 : ((a₁ : ℝ) - (b₁ : ℝ)) = -((k : ℝ) + (l : ℝ)) := by rw [hb1]; push_cast; ring
      have hcast2 : ((a₂ : ℝ) - (b₂ : ℝ)) = -(k : ℝ) := by rw [hb2]; push_cast; ring
      rw [hcast1, hcast2]; rw [← hb1, ← hb2] at hdiag; linarith

private lemma a2_six_normal_cone {n : ℕ} (N : Matrix (Fin 2) (Fin n) ℤ)
    (hcols : ∀ j : Fin n,
      (N 0 j = 0 ∧ N 1 j = 0) ∨
      (N 0 j = 1 ∧ N 1 j = 0) ∨ (N 0 j = -1 ∧ N 1 j = 0) ∨
      (N 0 j = 0 ∧ N 1 j = 1) ∨ (N 0 j = 0 ∧ N 1 j = -1) ∨
      (N 0 j = 1 ∧ N 1 j = 1) ∨ (N 0 j = -1 ∧ N 1 j = -1))
    (u : Fin 2 → ℤ)
    (hnorm : ∀ (c₀ c₁ : ℤ),
      ((c₀ = 1 ∧ c₁ = 0) ∨ (c₀ = -1 ∧ c₁ = 0) ∨ (c₀ = 0 ∧ c₁ = 1) ∨
       (c₀ = 0 ∧ c₁ = -1) ∨ (c₀ = 1 ∧ c₁ = -1) ∨ (c₀ = -1 ∧ c₁ = 1)) →
      (∀ j : Fin n, 0 ≤ c₀ * N 0 j + c₁ * N 1 j) → 0 ≤ c₀ * u 0 + c₁ * u 1) :
    ∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = u := by
  classical
  have hadd : ∀ {v₁ v₂ : Fin 2 → ℤ},
      (∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = v₁) →
      (∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = v₂) →
      ∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = v₁ + v₂ := by
    rintro v₁ v₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    refine ⟨fun j => y₁ j + y₂ j, ?_⟩
    have h : (fun j => ((y₁ j + y₂ j : ℕ) : ℤ)) = (fun j => (y₁ j : ℤ)) + (fun j => (y₂ j : ℤ)) := by
      funext j; push_cast; rfl
    rw [h, Matrix.mulVec_add, hy₁, hy₂]
  have hsmul : ∀ (k : ℕ) {v : Fin 2 → ℤ},
      (∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = v) →
      ∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = (k : ℤ) • v := by
    rintro k v ⟨y, hy⟩
    refine ⟨fun j => k * y j, ?_⟩
    have h : (fun j => ((k * y j : ℕ) : ℤ)) = (k : ℤ) • (fun j => (y j : ℤ)) := by
      funext j; push_cast; rfl
    rw [h, Matrix.mulVec_smul, hy]
  have hzero : ∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = 0 :=
    ⟨0, by ext i; simp [Matrix.mulVec, dotProduct]⟩
  have hcol : ∀ (a b : ℤ), (∃ j : Fin n, N 0 j = a ∧ N 1 j = b) →
      ∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = ![a, b] := by
    rintro a b ⟨j₀, hj0, hj1⟩
    refine ⟨fun j => if j = j₀ then 1 else 0, ?_⟩
    ext i; fin_cases i
    · change (∑ j : Fin n, N 0 j * ((if j = j₀ then 1 else 0 : ℕ) : ℤ)) = a
      simp [mul_ite, hj0]
    · change (∑ j : Fin n, N 1 j * ((if j = j₀ then 1 else 0 : ℕ) : ℤ)) = b
      simp [mul_ite, hj1]
  have hcomb : ∀ (k₁ k₂ : ℕ) (v₁ v₂ : Fin 2 → ℤ),
      (k₁ = 0 ∨ ∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = v₁) →
      (k₂ = 0 ∨ ∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = v₂) →
      (k₁ : ℤ) • v₁ + (k₂ : ℤ) • v₂ = u →
      ∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = u := by
    intro k₁ k₂ v₁ v₂ hv₁ hv₂ heq
    rw [← heq]
    refine hadd ?_ ?_
    · rcases hv₁ with rfl | hv₁
      · simpa using hzero
      · exact hsmul k₁ hv₁
    · rcases hv₂ with rfl | hv₂
      · simpa using hzero
      · exact hsmul k₂ hv₂
  -- Six ray reachability lemmas (either in ℕ-span or forced 0 by active normal)
  have hray_p1 : (∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = ![1, 0]) ∨
      u 0 ≤ 0 ∨ u 0 - u 1 ≤ 0 := by
    by_cases h1 : ∃ j, N 0 j = 1 ∧ N 1 j = 0
    · exact Or.inl (hcol 1 0 h1)
    · by_cases h2 : ∃ j, N 0 j = 1 ∧ N 1 j = 1
      · by_cases h3 : ∃ j, N 0 j = 0 ∧ N 1 j = -1
        · left
          have h := hadd (hcol 1 1 h2) (hcol 0 (-1) h3)
          have heq : (![1, 1] + ![0, -1] : Fin 2 → ℤ) = ![1, 0] := by ext i; fin_cases i <;> decide
          rwa [heq] at h
        · right; right
          have hact := hnorm (-1) 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))) fun j => by
            rcases hcols j with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · omega
            · exact absurd ⟨j, a, b⟩ h1
            · omega
            · omega
            · exact absurd ⟨j, a, b⟩ h3
            · omega
            · omega
          omega
      · right; left
        have hact := hnorm (-1) 0 (Or.inr (Or.inl ⟨rfl, rfl⟩)) fun j => by
          rcases hcols j with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · omega
          · exact absurd ⟨j, a, b⟩ h1
          · omega
          · omega
          · omega
          · exact absurd ⟨j, a, b⟩ h2
          · omega
        omega
  have hray_m1 : (∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = ![-1, 0]) ∨
      0 ≤ u 0 ∨ 0 ≤ u 0 - u 1 := by
    by_cases h1 : ∃ j, N 0 j = -1 ∧ N 1 j = 0
    · exact Or.inl (hcol (-1) 0 h1)
    · by_cases h2 : ∃ j, N 0 j = -1 ∧ N 1 j = -1
      · by_cases h3 : ∃ j, N 0 j = 0 ∧ N 1 j = 1
        · left
          have h := hadd (hcol (-1) (-1) h2) (hcol 0 1 h3)
          have heq : (![-1, -1] + ![0, 1] : Fin 2 → ℤ) = ![-1, 0] := by ext i; fin_cases i <;> decide
          rwa [heq] at h
        · right; right
          have hact := hnorm 1 (-1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) fun j => by
            rcases hcols j with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · omega
            · omega
            · exact absurd ⟨j, a, b⟩ h1
            · exact absurd ⟨j, a, b⟩ h3
            · omega
            · omega
            · omega
          omega
      · right; left
        have hact := hnorm 1 0 (Or.inl ⟨rfl, rfl⟩) fun j => by
          rcases hcols j with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · omega
          · omega
          · exact absurd ⟨j, a, b⟩ h1
          · omega
          · omega
          · omega
          · exact absurd ⟨j, a, b⟩ h2
        omega
  have hray_p2 : (∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = ![0, 1]) ∨
      u 1 ≤ 0 ∨ 0 ≤ u 0 - u 1 := by
    by_cases h1 : ∃ j, N 0 j = 0 ∧ N 1 j = 1
    · exact Or.inl (hcol 0 1 h1)
    · by_cases h2 : ∃ j, N 0 j = 1 ∧ N 1 j = 1
      · by_cases h3 : ∃ j, N 0 j = -1 ∧ N 1 j = 0
        · left
          have h := hadd (hcol 1 1 h2) (hcol (-1) 0 h3)
          have heq : (![1, 1] + ![-1, 0] : Fin 2 → ℤ) = ![0, 1] := by ext i; fin_cases i <;> decide
          rwa [heq] at h
        · right; right
          have hact := hnorm 1 (-1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) fun j => by
            rcases hcols j with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · omega
            · omega
            · exact absurd ⟨j, a, b⟩ h3
            · exact absurd ⟨j, a, b⟩ h1
            · omega
            · omega
            · omega
          omega
      · right; left
        have hact := hnorm 0 (-1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) fun j => by
          rcases hcols j with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · omega
          · omega
          · omega
          · exact absurd ⟨j, a, b⟩ h1
          · omega
          · exact absurd ⟨j, a, b⟩ h2
          · omega
        omega
  have hray_m2 : (∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = ![0, -1]) ∨
      0 ≤ u 1 ∨ u 0 - u 1 ≤ 0 := by
    by_cases h1 : ∃ j, N 0 j = 0 ∧ N 1 j = -1
    · exact Or.inl (hcol 0 (-1) h1)
    · by_cases h2 : ∃ j, N 0 j = -1 ∧ N 1 j = -1
      · by_cases h3 : ∃ j, N 0 j = 1 ∧ N 1 j = 0
        · left
          have h := hadd (hcol (-1) (-1) h2) (hcol 1 0 h3)
          have heq : (![-1, -1] + ![1, 0] : Fin 2 → ℤ) = ![0, -1] := by ext i; fin_cases i <;> decide
          rwa [heq] at h
        · right; right
          have hact := hnorm (-1) 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))) fun j => by
            rcases hcols j with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · omega
            · exact absurd ⟨j, a, b⟩ h3
            · omega
            · omega
            · exact absurd ⟨j, a, b⟩ h1
            · omega
            · omega
          omega
      · right; left
        have hact := hnorm 0 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) fun j => by
          rcases hcols j with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · omega
          · omega
          · omega
          · omega
          · exact absurd ⟨j, a, b⟩ h1
          · omega
          · exact absurd ⟨j, a, b⟩ h2
        omega
  have hray_p12 : (∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = ![1, 1]) ∨
      u 0 ≤ 0 ∨ u 1 ≤ 0 := by
    by_cases h1 : ∃ j, N 0 j = 1 ∧ N 1 j = 1
    · exact Or.inl (hcol 1 1 h1)
    · by_cases h2 : ∃ j, N 0 j = 1 ∧ N 1 j = 0
      · by_cases h3 : ∃ j, N 0 j = 0 ∧ N 1 j = 1
        · left
          have h := hadd (hcol 1 0 h2) (hcol 0 1 h3)
          have heq : (![1, 0] + ![0, 1] : Fin 2 → ℤ) = ![1, 1] := by ext i; fin_cases i <;> decide
          rwa [heq] at h
        · right; right
          have hact := hnorm 0 (-1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) fun j => by
            rcases hcols j with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · omega
            · omega
            · omega
            · exact absurd ⟨j, a, b⟩ h3
            · omega
            · exact absurd ⟨j, a, b⟩ h1
            · omega
          omega
      · right; left
        have hact := hnorm (-1) 0 (Or.inr (Or.inl ⟨rfl, rfl⟩)) fun j => by
          rcases hcols j with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · omega
          · exact absurd ⟨j, a, b⟩ h2
          · omega
          · omega
          · omega
          · exact absurd ⟨j, a, b⟩ h1
          · omega
        omega
  have hray_m12 : (∃ y : Fin n → ℕ, N.mulVec (fun j => (y j : ℤ)) = ![-1, -1]) ∨
      0 ≤ u 0 ∨ 0 ≤ u 1 := by
    by_cases h1 : ∃ j, N 0 j = -1 ∧ N 1 j = -1
    · exact Or.inl (hcol (-1) (-1) h1)
    · by_cases h2 : ∃ j, N 0 j = -1 ∧ N 1 j = 0
      · by_cases h3 : ∃ j, N 0 j = 0 ∧ N 1 j = -1
        · left
          have h := hadd (hcol (-1) 0 h2) (hcol 0 (-1) h3)
          have heq : (![-1, 0] + ![0, -1] : Fin 2 → ℤ) = ![-1, -1] := by ext i; fin_cases i <;> decide
          rwa [heq] at h
        · right; right
          have hact := hnorm 0 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) fun j => by
            rcases hcols j with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · omega
            · omega
            · omega
            · omega
            · exact absurd ⟨j, a, b⟩ h3
            · omega
            · exact absurd ⟨j, a, b⟩ h1
          omega
      · right; left
        have hact := hnorm 1 0 (Or.inl ⟨rfl, rfl⟩) fun j => by
          rcases hcols j with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · omega
          · omega
          · exact absurd ⟨j, a, b⟩ h2
          · omega
          · omega
          · omega
          · exact absurd ⟨j, a, b⟩ h1
        omega
  -- Dispatch on the 6 sectors of ℤ²!
  by_cases hx : 0 ≤ u 0 <;> by_cases hy : 0 ≤ u 1
  · by_cases hxy : u 1 ≤ u 0
    · refine hcomb (u 0 - u 1).toNat (u 1).toNat ![1, 0] ![1, 1] ?_ ?_ ?_
      · rcases hray_p1 with h | h | h
        · exact Or.inr h
        · left; omega
        · left; omega
      · rcases hray_p12 with h | h | h
        · exact Or.inr h
        · left; omega
        · left; omega
      · ext i; fin_cases i <;> simp <;> omega
    · refine hcomb (u 1 - u 0).toNat (u 0).toNat ![0, 1] ![1, 1] ?_ ?_ ?_
      · rcases hray_p2 with h | h | h
        · exact Or.inr h
        · left; omega
        · left; omega
      · rcases hray_p12 with h | h | h
        · exact Or.inr h
        · left; omega
        · left; omega
      · ext i; fin_cases i <;> simp <;> omega
  · refine hcomb (u 0).toNat (-u 1).toNat ![1, 0] ![0, -1] ?_ ?_ ?_
    · rcases hray_p1 with h | h | h
      · exact Or.inr h
      · left; omega
      · left; omega
    · rcases hray_m2 with h | h | h
      · exact Or.inr h
      · left; omega
      · left; omega
    · ext i; fin_cases i <;> simp <;> omega
  · refine hcomb (-u 0).toNat (u 1).toNat ![-1, 0] ![0, 1] ?_ ?_ ?_
    · rcases hray_m1 with h | h | h
      · exact Or.inr h
      · left; omega
      · left; omega
    · rcases hray_p2 with h | h | h
      · exact Or.inr h
      · left; omega
      · left; omega
    · ext i; fin_cases i <;> simp <;> omega
  · by_cases hxy : u 1 ≤ u 0
    · refine hcomb (u 0 - u 1).toNat (-u 0).toNat ![0, -1] ![-1, -1] ?_ ?_ ?_
      · rcases hray_m2 with h | h | h
        · exact Or.inr h
        · left; omega
        · left; omega
      · rcases hray_m12 with h | h | h
        · exact Or.inr h
        · left; omega
        · left; omega
      · ext i; fin_cases i <;> simp <;> omega
    · refine hcomb (u 1 - u 0).toNat (-u 1).toNat ![-1, 0] ![-1, -1] ?_ ?_ ?_
      · rcases hray_m1 with h | h | h
        · exact Or.inr h
        · left; omega
        · left; omega
      · rcases hray_m12 with h | h | h
        · exact Or.inr h
        · left; omega
        · left; omega
      · ext i; fin_cases i <;> simp <;> omega

private lemma positive_cone_rank2_case {n : ℕ} (N : Matrix (Fin 2) (Fin n) ℤ)
    (hcols : ∀ j : Fin n,
      (N 0 j = 1 ∧ N 1 j = 0) ∨ (N 0 j = 0 ∧ N 1 j = 1) ∨ (N 0 j = 1 ∧ N 1 j = 1))
    (hrank2 : (∃ j₁ j₂ : Fin n, N 0 j₁ * N 1 j₂ - N 0 j₂ * N 1 j₁ ≠ 0))
    (w : (Fin 2 → ℤ) → ℝ) (b : Fin 2 → ℤ)
    (hw : ∀ u, 0 ≤ w u) (hsum : HasSum w 1)
    (hmom : ∀ i, HasSum (fun u : Fin 2 → ℤ => w u * (u i : ℝ)) (b i : ℝ)) :
    @ite ℝ≥0∞ (∃ u, 0 < w u ∧
        ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal = 0)
      (Classical.propDecidable _) 0
      (⨆ s : Finset (Fin 2 → ℤ), ∏ u ∈ s, ENNReal.rpow
        (({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal) (w u))
      ≤ ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = b} : Set _).encard.toENNReal := by
  classical
  let P1 : Finset (Fin n) := Finset.univ.filter fun j => N 0 j = 1 ∧ N 1 j = 0
  let P2 : Finset (Fin n) := Finset.univ.filter fun j => N 0 j = 0 ∧ N 1 j = 1
  let P3 : Finset (Fin n) := Finset.univ.filter fun j => N 0 j = 1 ∧ N 1 j = 1
  have hpart_mem : ∀ j : Fin n, j ∈ P1 ∨ j ∈ P2 ∨ j ∈ P3 := fun j => by
    simp only [P1, P2, P3, Finset.mem_filter, Finset.mem_univ, true_and]; exact hcols j
  have hdisj12 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [P1, P2, Finset.mem_filter] at h1 h2; omega
  have hdisj13 : Disjoint P1 P3 := by
    rw [Finset.disjoint_left]; intro j h1 h3
    simp only [P1, P3, Finset.mem_filter] at h1 h3; omega
  have hdisj23 : Disjoint P2 P3 := by
    rw [Finset.disjoint_left]; intro j h2 h3
    simp only [P2, P3, Finset.mem_filter] at h2 h3; omega
  have huniv : P1 ∪ P2 ∪ P3 = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hpart_mem j with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hmul0 : ∀ y : Fin n → ℕ,
      N.mulVec (fun j => (y j : ℤ)) 0 =
        ((∑ j ∈ P1, y j + ∑ j ∈ P3, y j : ℕ) : ℤ) := by
    intro y
    simp only [Matrix.mulVec, dotProduct, Nat.cast_add, Nat.cast_sum]
    rw [← huniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.sum_union hdisj12]
    have s1 : ∑ j ∈ P1, N 0 j * (y j : ℤ) = ∑ j ∈ P1, (y j : ℤ) :=
      Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2.1, one_mul]
    have s2 : ∑ j ∈ P2, N 0 j * (y j : ℤ) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [(Finset.mem_filter.mp hj).2.1, zero_mul]
    have s3 : ∑ j ∈ P3, N 0 j * (y j : ℤ) = ∑ j ∈ P3, (y j : ℤ) :=
      Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2.1, one_mul]
    rw [s1, s2, s3, add_zero]
  have hmul1 : ∀ y : Fin n → ℕ,
      N.mulVec (fun j => (y j : ℤ)) 1 =
        ((∑ j ∈ P2, y j + ∑ j ∈ P3, y j : ℕ) : ℤ) := by
    intro y
    simp only [Matrix.mulVec, dotProduct, Nat.cast_add, Nat.cast_sum]
    rw [← huniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.sum_union hdisj12]
    have s1 : ∑ j ∈ P1, N 1 j * (y j : ℤ) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [(Finset.mem_filter.mp hj).2.2, zero_mul]
    have s2 : ∑ j ∈ P2, N 1 j * (y j : ℤ) = ∑ j ∈ P2, (y j : ℤ) :=
      Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2.2, one_mul]
    have s3 : ∑ j ∈ P3, N 1 j * (y j : ℤ) = ∑ j ∈ P3, (y j : ℤ) :=
      Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2.2, one_mul]
    rw [s1, s2, s3, zero_add]
  -- Helper for the 2-type product case (P3 = ∅, P1.Nonempty, P2.Nonempty)
  have hprod_case : ∀ (N' : Matrix (Fin 2) (Fin n) ℤ),
      (∀ j, (N' 0 j = 1 ∧ N' 1 j = 0) ∨ (N' 0 j = 0 ∧ N' 1 j = 1)) →
      (∃ j, N' 0 j = 1 ∧ N' 1 j = 0) → (∃ j, N' 0 j = 0 ∧ N' 1 j = 1) →
      ∀ (w' : (Fin 2 → ℤ) → ℝ) (b' : Fin 2 → ℤ),
        (∀ u, 0 ≤ w' u) → HasSum w' 1 →
        (∀ i, HasSum (fun u : Fin 2 → ℤ => w' u * (u i : ℝ)) (b' i : ℝ)) →
        @ite ℝ≥0∞ (∃ u, 0 < w' u ∧
            ({y : Fin n → ℕ | N'.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal = 0)
          (Classical.propDecidable _) 0
          (⨆ s : Finset (Fin 2 → ℤ), ∏ u ∈ s, ENNReal.rpow
            (({y : Fin n → ℕ | N'.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal) (w' u))
          ≤ ({y : Fin n → ℕ | N'.mulVec (fun j => (y j : ℤ)) = b'} : Set _).encard.toENNReal := by
    intro N' hN' h1e h2e w' b' hw' hsum' hmom'
    let Q1 : Finset (Fin n) := Finset.univ.filter fun j => N' 0 j = 1 ∧ N' 1 j = 0
    let Q2 : Finset (Fin n) := Finset.univ.filter fun j => N' 0 j = 0 ∧ N' 1 j = 1
    have hQ1 : 1 ≤ Q1.card := Finset.card_pos.mpr (by
      obtain ⟨j, hj⟩ := h1e; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
    have hQ2 : 1 ≤ Q2.card := Finset.card_pos.mpr (by
      obtain ⟨j, hj⟩ := h2e; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
    have hQdisj : Disjoint Q1 Q2 := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Q1, Q2, Finset.mem_filter] at h1 h2; omega
    have hQuniv : Q1 ∪ Q2 = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Q1, Q2, Finset.mem_filter,
        true_and]; exact hN' j
    have hN'0 : ∀ y : Fin n → ℕ, N'.mulVec (fun j => (y j : ℤ)) 0 = ((∑ j ∈ Q1, y j : ℕ) : ℤ) := by
      intro y; simp only [Matrix.mulVec, dotProduct, Nat.cast_sum]
      rw [← hQuniv, Finset.sum_union hQdisj]
      have s1 : ∑ j ∈ Q1, N' 0 j * (y j : ℤ) = ∑ j ∈ Q1, (y j : ℤ) :=
        Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2.1, one_mul]
      have s2 : ∑ j ∈ Q2, N' 0 j * (y j : ℤ) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [(Finset.mem_filter.mp hj).2.1, zero_mul]
      rw [s1, s2, add_zero]
    have hN'1 : ∀ y : Fin n → ℕ, N'.mulVec (fun j => (y j : ℤ)) 1 = ((∑ j ∈ Q2, y j : ℕ) : ℤ) := by
      intro y; simp only [Matrix.mulVec, dotProduct, Nat.cast_sum]
      rw [← hQuniv, Finset.sum_union hQdisj]
      have s1 : ∑ j ∈ Q1, N' 1 j * (y j : ℤ) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [(Finset.mem_filter.mp hj).2.2, zero_mul]
      have s2 : ∑ j ∈ Q2, N' 1 j * (y j : ℤ) = ∑ j ∈ Q2, (y j : ℤ) :=
        Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2.2, one_mul]
      rw [s1, s2, zero_add]
    refine weightedProduct_le_of_finite _ _ _ _ fun hpos' s => ?_
    have hnn' : ∀ u, 0 < w' u → 0 ≤ u 0 ∧ 0 ≤ u 1 := by
      intro u hwu
      have hne : ({y : Fin n → ℕ | N'.mulVec (fun j => (y j : ℤ)) = u} : Set _).Nonempty := by
        by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
        exact hpos' u hwu (by simp [hem])
      obtain ⟨y, hy⟩ := hne
      have h0 := congr_fun hy 0; rw [hN'0] at h0
      have h1 := congr_fun hy 1; rw [hN'1] at h1
      omega
    have hb0 : 0 ≤ b' 0 := by
      have h := hasSum_nonneg_linear w' b' hw' hmom' ![1, 0] fun u hwu => by
        simpa using (hnn' u hwu).1
      simpa using h
    have hb1 : 0 ≤ b' 1 := by
      have h := hasSum_nonneg_linear w' b' hw' hmom' ![0, 1] fun u hwu => by
        simpa using (hnn' u hwu).2
      simpa using h
    let c : (Fin 2 → ℤ) → ℕ := fun u =>
      if 0 ≤ u 0 ∧ 0 ≤ u 1 then
        Nat.choose ((u 0).toNat + Q1.card - 1) (Q1.card - 1) *
          Nat.choose ((u 1).toNat + Q2.card - 1) (Q2.card - 1)
      else 0
    have hfiber : ∀ u : Fin 2 → ℤ, 0 ≤ u 0 → 0 ≤ u 1 →
        ({y : Fin n → ℕ | N'.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal =
          (c u : ℝ≥0∞) := by
      intro u hu0 hu1
      let eSplit : {y : Fin n → ℕ // N'.mulVec (fun j => (y j : ℤ)) = u} ≃
          {y₁ : ↥Q1 → ℕ // ∑ j, y₁ j = (u 0).toNat} ×
          {y₂ : ↥Q2 → ℕ // ∑ j, y₂ j = (u 1).toNat} :=
        { toFun := fun ⟨y, hy⟩ =>
            (⟨fun a => y a.1, by
              have h0 := congr_fun hy 0; rw [hN'0] at h0
              rw [Finset.sum_coe_sort Q1 y]; omega⟩,
             ⟨fun a => y a.1, by
              have h1 := congr_fun hy 1; rw [hN'1] at h1
              rw [Finset.sum_coe_sort Q2 y]; omega⟩)
          invFun := fun ⟨y₁, y₂⟩ =>
            ⟨fun j => if h1 : j ∈ Q1 then y₁.1 ⟨j, h1⟩
              else if h2 : j ∈ Q2 then y₂.1 ⟨j, h2⟩ else 0, by
              ext i; fin_cases i
              · change N'.mulVec (fun j => ((if h1 : j ∈ Q1 then y₁.1 ⟨j, h1⟩
                    else if h2 : j ∈ Q2 then y₂.1 ⟨j, h2⟩ else 0 : ℕ) : ℤ)) 0 = u 0
                rw [hN'0]
                have hs : ∑ j ∈ Q1, (if h1 : j ∈ Q1 then y₁.1 ⟨j, h1⟩
                    else if h2 : j ∈ Q2 then y₂.1 ⟨j, h2⟩ else 0) = (u 0).toNat := by
                  trans ∑ a : ↥Q1, y₁.1 a
                  · rw [← Finset.sum_coe_sort Q1]
                    refine Finset.sum_congr rfl fun a _ => by simp
                  · exact y₁.2
                rw [hs]; omega
              · change N'.mulVec (fun j => ((if h1 : j ∈ Q1 then y₁.1 ⟨j, h1⟩
                    else if h2 : j ∈ Q2 then y₂.1 ⟨j, h2⟩ else 0 : ℕ) : ℤ)) 1 = u 1
                rw [hN'1]
                have hs : ∑ j ∈ Q2, (if h1 : j ∈ Q1 then y₁.1 ⟨j, h1⟩
                    else if h2 : j ∈ Q2 then y₂.1 ⟨j, h2⟩ else 0) = (u 1).toNat := by
                  trans ∑ a : ↥Q2, y₂.1 a
                  · rw [← Finset.sum_coe_sort Q2]
                    refine Finset.sum_congr rfl fun a _ => by
                      have hnot1 : a.1 ∉ Q1 := Finset.disjoint_right.mp hQdisj a.2
                      simp [hnot1]
                  · exact y₂.2
                rw [hs]; omega⟩
          left_inv := fun ⟨y, _⟩ => by
            apply Subtype.ext; funext j
            by_cases h1 : j ∈ Q1
            · simp [h1]
            · have h2 : j ∈ Q2 := by
                have hm : j ∈ Q1 ∪ Q2 := hQuniv ▸ Finset.mem_univ j
                exact (Finset.mem_union.mp hm).resolve_left h1
              simp [h1, h2]
          right_inv := fun ⟨y₁, y₂⟩ => by
            apply Prod.ext
            · apply Subtype.ext; funext ⟨j, hj⟩; simp [hj]
            · apply Subtype.ext; funext ⟨j, hj⟩
              have hnot1 : j ∉ Q1 := Finset.disjoint_right.mp hQdisj hj
              simp [hnot1, hj] }
      have hfin : ({y : Fin n → ℕ | N'.mulVec (fun j => (y j : ℤ)) = u} : Set _).Finite := by
        have hsub : ({y : Fin n → ℕ | N'.mulVec (fun j => (y j : ℤ)) = u} : Set _) ⊆
            Set.pi Set.univ fun _ : Fin n => Set.Iio ((u 0).toNat + (u 1).toNat + 1) := by
          intro y hy j _
          change y j < (u 0).toNat + (u 1).toNat + 1
          have h0 := congr_fun hy 0; rw [hN'0] at h0
          have h1 := congr_fun hy 1; rw [hN'1] at h1
          rcases Finset.mem_union.mp (hQuniv ▸ Finset.mem_univ j) with hj1 | hj2
          · have hle := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) hj1
            omega
          · have hle := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) hj2
            omega
        exact (Set.Finite.pi fun _ => Set.finite_lt_nat _).subset hsub
      rw [hfin.encard_eq_coe, ENat.toENNReal_coe, ← Set.ncard_def, ← Nat.card_coe_set_eq]
      change ((Nat.card {y : Fin n → ℕ // N'.mulVec (fun j => (y j : ℤ)) = u} : ℕ) : ℝ≥0∞) = (c u : ℝ≥0∞)
      rw [Nat.card_congr eSplit, Nat.card_prod,
        card_finset_sum_eq Q1 _ hQ1, card_finset_sum_eq Q2 _ hQ2]
      simp [c, hu0, hu1]
    let lam : Fin 2 → ℝ :=
      ![Real.log (Nat.choose ((b' 0).toNat + 1 + Q1.card - 1) (Q1.card - 1) : ℝ) -
          Real.log (Nat.choose ((b' 0).toNat + Q1.card - 1) (Q1.card - 1) : ℝ),
        Real.log (Nat.choose ((b' 1).toNat + 1 + Q2.card - 1) (Q2.card - 1) : ℝ) -
          Real.log (Nat.choose ((b' 1).toNat + Q2.card - 1) (Q2.card - 1) : ℝ)]
    refine weightedProduct_le_of_support_hyperplane _ w' b' hw' hsum' hmom' c ?_ ?_ lam ?_ s
    · intro u hwu
      obtain ⟨hu0, hu1⟩ := hnn' u hwu
      exact ⟨hfiber u hu0 hu1, by
        simp [c, hu0, hu1, Nat.mul_pos (choose_pos_nat _ _ hQ1) (choose_pos_nat _ _ hQ2)]⟩
    · exact ⟨hfiber b' hb0 hb1, by
        simp [c, hb0, hb1, Nat.mul_pos (choose_pos_nat _ _ hQ1) (choose_pos_nat _ _ hQ2)]⟩
    · intro u hwu
      obtain ⟨hu0, hu1⟩ := hnn' u hwu
      have hp1u : (0 : ℝ) < (Nat.choose ((u 0).toNat + Q1.card - 1) (Q1.card - 1) : ℝ) := by
        exact_mod_cast choose_pos_nat _ _ hQ1
      have hp2u : (0 : ℝ) < (Nat.choose ((u 1).toNat + Q2.card - 1) (Q2.card - 1) : ℝ) := by
        exact_mod_cast choose_pos_nat _ _ hQ2
      have hp1b : (0 : ℝ) < (Nat.choose ((b' 0).toNat + Q1.card - 1) (Q1.card - 1) : ℝ) := by
        exact_mod_cast choose_pos_nat _ _ hQ1
      have hp2b : (0 : ℝ) < (Nat.choose ((b' 1).toNat + Q2.card - 1) (Q2.card - 1) : ℝ) := by
        exact_mod_cast choose_pos_nat _ _ hQ2
      simp only [c, hu0, hu1, hb0, hb1, and_self, ↓reduceIte, Nat.cast_mul,
        Real.log_mul hp1u.ne' hp2u.ne', Real.log_mul hp1b.ne' hp2b.ne',
        Fin.sum_univ_two, lam, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := choose_support_line Q1.card hQ1 (b' 0).toNat (u 0).toNat
      have h2 := choose_support_line Q2.card hQ2 (b' 1).toNat (u 1).toNat
      have hcu0 : ((u 0).toNat : ℝ) = (u 0 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hu0
      have hcu1 : ((u 1).toNat : ℝ) = (u 1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hu1
      have hcb0 : ((b' 0).toNat : ℝ) = (b' 0 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb0
      have hcb1 : ((b' 1).toNat : ℝ) = (b' 1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb1
      rw [hcu0, hcb0] at h1
      rw [hcu1, hcb1] at h2
      linarith
  -- Now split on whether any of P1, P2, P3 is empty!
  by_cases hP3 : P3 = ∅
  · have hcols2 : ∀ j : Fin n, (N 0 j = 1 ∧ N 1 j = 0) ∨ (N 0 j = 0 ∧ N 1 j = 1) := by
      intro j
      rcases hcols j with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have : j ∈ P3 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
        rw [hP3] at this; exact Finset.notMem_empty j this
    obtain ⟨j₁, j₂, hdet⟩ := hrank2
    have h1e : ∃ j, N 0 j = 1 ∧ N 1 j = 0 := by
      rcases hcols2 j₁ with h1 | h1 <;> rcases hcols2 j₂ with h2 | h2
      · exact ⟨j₁, h1⟩
      · exact ⟨j₁, h1⟩
      · exact ⟨j₂, h2⟩
      · exfalso; rw [h1.1, h1.2, h2.1, h2.2] at hdet; omega
    have h2e : ∃ j, N 0 j = 0 ∧ N 1 j = 1 := by
      rcases hcols2 j₁ with h1 | h1 <;> rcases hcols2 j₂ with h2 | h2
      · exfalso; rw [h1.1, h1.2, h2.1, h2.2] at hdet; omega
      · exact ⟨j₂, h2⟩
      · exact ⟨j₁, h1⟩
      · exact ⟨j₁, h1⟩
    exact hprod_case N hcols2 h1e h2e w b hw hsum hmom
  · by_cases hP1 : P1 = ∅
    · -- Shear L = !![1, 0; -1, 1], C = !![1, 0; 1, 1]: sends (0,1) -> (0,1), (1,1) -> (1,0)!
      let L : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, 1]
      let C : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]
      have hLC : L * C = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
      have hCL : C * L = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
      have hL00 : L 0 0 = 1 := rfl
      have hL01 : L 0 1 = 0 := rfl
      have hL10 : L 1 0 = -1 := rfl
      have hL11 : L 1 1 = 1 := rfl
      let N' : Matrix (Fin 2) (Fin n) ℤ := L * N
      have hMN' : N = C * N' := by rw [← Matrix.mul_assoc, hCL, Matrix.one_mul]
      refine matrix_transport N N' C L hMN' hLC ?_ w b hw hsum hmom
      have hN'val : ∀ j : Fin n, N' 0 j = N 0 j ∧ N' 1 j = -N 0 j + N 1 j := fun j => by
        constructor <;> simp [N', Matrix.mul_apply, Fin.sum_univ_two, hL00, hL01, hL10, hL11]
      have hcols' : ∀ j : Fin n, (N' 0 j = 1 ∧ N' 1 j = 0) ∨ (N' 0 j = 0 ∧ N' 1 j = 1) := by
        intro j
        obtain ⟨hn0, hn1⟩ := hN'val j
        rcases hcols j with h | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exfalso; have : j ∈ P1 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
          rw [hP1] at this; exact Finset.notMem_empty j this
        · right; omega
        · left; omega
      have hP3ne : P3.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP3
      obtain ⟨j3, hj3⟩ := hP3ne
      have h1e : ∃ j, N' 0 j = 1 ∧ N' 1 j = 0 := by
        have h := (Finset.mem_filter.mp hj3).2
        obtain ⟨hn0, hn1⟩ := hN'val j3
        exact ⟨j3, by omega, by omega⟩
      have hP2ne : P2.Nonempty := by
        by_contra hP2
        rw [Finset.not_nonempty_iff_eq_empty] at hP2
        obtain ⟨j₁, j₂, hdet⟩ := hrank2
        have hj1 : N 0 j₁ = 1 ∧ N 1 j₁ = 1 := by
          rcases hpart_mem j₁ with h | h | h
          · rw [hP1] at h; exact absurd h (Finset.notMem_empty _)
          · rw [hP2] at h; exact absurd h (Finset.notMem_empty _)
          · exact (Finset.mem_filter.mp h).2
        have hj2 : N 0 j₂ = 1 ∧ N 1 j₂ = 1 := by
          rcases hpart_mem j₂ with h | h | h
          · rw [hP1] at h; exact absurd h (Finset.notMem_empty _)
          · rw [hP2] at h; exact absurd h (Finset.notMem_empty _)
          · exact (Finset.mem_filter.mp h).2
        rw [hj1.1, hj1.2, hj2.1, hj2.2] at hdet; omega
      obtain ⟨j2, hj2⟩ := hP2ne
      have h2e : ∃ j, N' 0 j = 0 ∧ N' 1 j = 1 := by
        have h := (Finset.mem_filter.mp hj2).2
        obtain ⟨hn0, hn1⟩ := hN'val j2
        exact ⟨j2, by omega, by omega⟩
      exact hprod_case N' hcols' h1e h2e
    · by_cases hP2 : P2 = ∅
      · -- Shear L = !![1, -1; 0, 1], C = !![1, 1; 0, 1]: sends (1,0) -> (1,0), (1,1) -> (0,1)!
        let L : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]
        let C : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
        have hLC : L * C = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
        have hCL : C * L = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
        have hL00 : L 0 0 = 1 := rfl
        have hL01 : L 0 1 = -1 := rfl
        have hL10 : L 1 0 = 0 := rfl
        have hL11 : L 1 1 = 1 := rfl
        let N' : Matrix (Fin 2) (Fin n) ℤ := L * N
        have hMN' : N = C * N' := by rw [← Matrix.mul_assoc, hCL, Matrix.one_mul]
        refine matrix_transport N N' C L hMN' hLC ?_ w b hw hsum hmom
        have hN'val : ∀ j : Fin n, N' 0 j = N 0 j - N 1 j ∧ N' 1 j = N 1 j := fun j => by
          constructor
          · simp [N', Matrix.mul_apply, Fin.sum_univ_two, hL00, hL01]; ring
          · simp [N', Matrix.mul_apply, Fin.sum_univ_two, hL10, hL11]
        have hcols' : ∀ j : Fin n, (N' 0 j = 1 ∧ N' 1 j = 0) ∨ (N' 0 j = 0 ∧ N' 1 j = 1) := by
          intro j
          obtain ⟨hn0, hn1⟩ := hN'val j
          rcases hcols j with ⟨h0, h1⟩ | h | ⟨h0, h1⟩
          · left; omega
          · exfalso; have : j ∈ P2 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
            rw [hP2] at this; exact Finset.notMem_empty j this
          · right; omega
        obtain ⟨j1, hj1⟩ := Finset.nonempty_iff_ne_empty.mpr hP1
        obtain ⟨j3, hj3⟩ := Finset.nonempty_iff_ne_empty.mpr hP3
        have h1e : ∃ j, N' 0 j = 1 ∧ N' 1 j = 0 := by
          have h := (Finset.mem_filter.mp hj1).2
          obtain ⟨hn0, hn1⟩ := hN'val j1
          exact ⟨j1, by omega, by omega⟩
        have h2e : ∃ j, N' 0 j = 0 ∧ N' 1 j = 1 := by
          have h := (Finset.mem_filter.mp hj3).2
          obtain ⟨hn0, hn1⟩ := hN'val j3
          exact ⟨j3, by omega, by omega⟩
        exact hprod_case N' hcols' h1e h2e
      · -- Full 3-type convolution case: P1, P2, P3 all nonempty!
        have hp1 : 1 ≤ P1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP1)
        have hp2 : 1 ≤ P2.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP2)
        have hp3 : 1 ≤ P3.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP3)
        refine weightedProduct_le_of_finite _ _ _ _ fun hpos s => ?_
        have hnn : ∀ u, 0 < w u → 0 ≤ u 0 ∧ 0 ≤ u 1 := by
          intro u hwu
          have hne : ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).Nonempty := by
            by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
            exact hpos u hwu (by simp [hem])
          obtain ⟨y, hy⟩ := hne
          have h0 := congr_fun hy 0; rw [hmul0] at h0
          have h1 := congr_fun hy 1; rw [hmul1] at h1
          omega
        have hb0 : 0 ≤ b 0 := by
          have h := hasSum_nonneg_linear w b hw hmom ![1, 0] fun u hwu => by simpa using (hnn u hwu).1
          simpa using h
        have hb1 : 0 ≤ b 1 := by
          have h := hasSum_nonneg_linear w b hw hmom ![0, 1] fun u hwu => by simpa using (hnn u hwu).2
          simpa using h
        let fNat : ℕ → ℕ → ℕ := fun x y =>
          ∑ t ∈ Finset.range (min x y + 1),
            Nat.choose (x - t + P1.card - 1) (P1.card - 1) *
            Nat.choose (y - t + P2.card - 1) (P2.card - 1) *
            Nat.choose (t + P3.card - 1) (P3.card - 1)
        have hfNat_pos : ∀ x y, 0 < fNat x y := by
          intro x y
          have h0mem : 0 ∈ Finset.range (min x y + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
          have hterm : 0 < Nat.choose (x - 0 + P1.card - 1) (P1.card - 1) *
              Nat.choose (y - 0 + P2.card - 1) (P2.card - 1) *
              Nat.choose (0 + P3.card - 1) (P3.card - 1) :=
            Nat.mul_pos (Nat.mul_pos (choose_pos_nat _ _ hp1) (choose_pos_nat _ _ hp2))
              (choose_pos_nat _ _ hp3)
          exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun t =>
            Nat.choose (x - t + P1.card - 1) (P1.card - 1) *
            Nat.choose (y - t + P2.card - 1) (P2.card - 1) *
            Nat.choose (t + P3.card - 1) (P3.card - 1)) (fun _ _ => Nat.zero_le _) h0mem)
        let c : (Fin 2 → ℤ) → ℕ := fun u =>
          if 0 ≤ u 0 ∧ 0 ≤ u 1 then fNat (u 0).toNat (u 1).toNat else 0
        have hfiber : ∀ u : Fin 2 → ℤ, 0 ≤ u 0 → 0 ≤ u 1 →
            ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal =
              (c u : ℝ≥0∞) := by
          intro u hu0 hu1
          set x := (u 0).toNat
          set z := (u 1).toNat
          have hfin : ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).Finite := by
            have hsub : ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _) ⊆
                Set.pi Set.univ fun _ : Fin n => Set.Iio (x + z + 1) := by
              intro y hy j _
              change y j < x + z + 1
              have h0 := congr_fun hy 0; rw [hmul0] at h0
              have h1 := congr_fun hy 1; rw [hmul1] at h1
              rcases hpart_mem j with hj | hj | hj
              · have hle := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) hj; omega
              · have hle := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) hj; omega
              · have hle := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) hj; omega
            exact (Set.Finite.pi fun _ => Set.finite_lt_nat _).subset hsub
          rw [hfin.encard_eq_coe, ENat.toENNReal_coe, ← Set.ncard_def, ← Nat.card_coe_set_eq]
          let eSigma : {y : Fin n → ℕ // N.mulVec (fun j => (y j : ℤ)) = u} ≃
              Σ t : Fin (min x z + 1),
                ({y₁ : ↥P1 → ℕ // ∑ j, y₁ j = x - t.1} ×
                 {y₂ : ↥P2 → ℕ // ∑ j, y₂ j = z - t.1}) ×
                {y₃ : ↥P3 → ℕ // ∑ j, y₃ j = t.1} :=
            { toFun := fun ⟨y, hy⟩ =>
                have h0 : ∑ j ∈ P1, y j + ∑ j ∈ P3, y j = x := by
                  have := congr_fun hy 0; rw [hmul0] at this; omega
                have h1 : ∑ j ∈ P2, y j + ∑ j ∈ P3, y j = z := by
                  have := congr_fun hy 1; rw [hmul1] at this; omega
                have hlt : ∑ j ∈ P3, y j < min x z + 1 := by
                  have hle : ∑ j ∈ P3, y j ≤ min x z := le_min (by omega) (by omega)
                  omega
                ⟨⟨∑ j ∈ P3, y j, hlt⟩,
                  (⟨fun a => y a.1, by simp only [Finset.sum_coe_sort P1 y]; omega⟩,
                   ⟨fun a => y a.1, by simp only [Finset.sum_coe_sort P2 y]; omega⟩),
                  ⟨fun a => y a.1, by simp only [Finset.sum_coe_sort P3 y]⟩⟩
              invFun := fun ⟨t, ⟨y₁, y₂⟩, y₃⟩ =>
                ⟨fun j => if h1 : j ∈ P1 then y₁.1 ⟨j, h1⟩
                  else if h2 : j ∈ P2 then y₂.1 ⟨j, h2⟩
                  else if h3 : j ∈ P3 then y₃.1 ⟨j, h3⟩ else 0, by
                  have hs1 : ∑ j ∈ P1, (if h1 : j ∈ P1 then y₁.1 ⟨j, h1⟩
                      else if h2 : j ∈ P2 then y₂.1 ⟨j, h2⟩
                      else if h3 : j ∈ P3 then y₃.1 ⟨j, h3⟩ else 0) = x - t.1 := by
                    trans ∑ a : ↥P1, y₁.1 a
                    · rw [← Finset.sum_coe_sort P1]; refine Finset.sum_congr rfl fun a _ => by simp
                    · exact y₁.2
                  have hs2 : ∑ j ∈ P2, (if h1 : j ∈ P1 then y₁.1 ⟨j, h1⟩
                      else if h2 : j ∈ P2 then y₂.1 ⟨j, h2⟩
                      else if h3 : j ∈ P3 then y₃.1 ⟨j, h3⟩ else 0) = z - t.1 := by
                    trans ∑ a : ↥P2, y₂.1 a
                    · rw [← Finset.sum_coe_sort P2]
                      refine Finset.sum_congr rfl fun a _ => by
                        have hnot1 : a.1 ∉ P1 := Finset.disjoint_right.mp hdisj12 a.2
                        simp [hnot1]
                    · exact y₂.2
                  have hs3 : ∑ j ∈ P3, (if h1 : j ∈ P1 then y₁.1 ⟨j, h1⟩
                      else if h2 : j ∈ P2 then y₂.1 ⟨j, h2⟩
                      else if h3 : j ∈ P3 then y₃.1 ⟨j, h3⟩ else 0) = t.1 := by
                    trans ∑ a : ↥P3, y₃.1 a
                    · rw [← Finset.sum_coe_sort P3]
                      refine Finset.sum_congr rfl fun a _ => by
                        have hnot1 : a.1 ∉ P1 := Finset.disjoint_right.mp hdisj13 a.2
                        have hnot2 : a.1 ∉ P2 := Finset.disjoint_right.mp hdisj23 a.2
                        simp [hnot1, hnot2]
                    · exact y₃.2
                  have ht_le : t.1 ≤ min x z := Nat.lt_succ_iff.mp t.2
                  have htx : t.1 ≤ x := ht_le.trans (min_le_left x z)
                  have htz : t.1 ≤ z := ht_le.trans (min_le_right x z)
                  ext i; fin_cases i
                  · change N.mulVec (fun j => ((if h1 : j ∈ P1 then y₁.1 ⟨j, h1⟩
                        else if h2 : j ∈ P2 then y₂.1 ⟨j, h2⟩
                        else if h3 : j ∈ P3 then y₃.1 ⟨j, h3⟩ else 0 : ℕ) : ℤ)) 0 = u 0
                    rw [hmul0, hs1, hs3]; omega
                  · change N.mulVec (fun j => ((if h1 : j ∈ P1 then y₁.1 ⟨j, h1⟩
                        else if h2 : j ∈ P2 then y₂.1 ⟨j, h2⟩
                        else if h3 : j ∈ P3 then y₃.1 ⟨j, h3⟩ else 0 : ℕ) : ℤ)) 1 = u 1
                    rw [hmul1, hs2, hs3]; omega⟩
              left_inv := fun ⟨y, _⟩ => by
                apply Subtype.ext; funext j
                rcases hpart_mem j with h1 | h2 | h3
                · simp [h1]
                · have hnot1 : j ∉ P1 := Finset.disjoint_right.mp hdisj12 h2
                  simp [hnot1, h2]
                · have hnot1 : j ∉ P1 := Finset.disjoint_right.mp hdisj13 h3
                  have hnot2 : j ∉ P2 := Finset.disjoint_right.mp hdisj23 h3
                  simp [hnot1, hnot2, h3]
              right_inv := fun ⟨t, ⟨y₁, y₂⟩, y₃⟩ => by
                let g : Fin n → ℕ := fun j => if h1 : j ∈ P1 then y₁.1 ⟨j, h1⟩
                  else if h2 : j ∈ P2 then y₂.1 ⟨j, h2⟩
                  else if h3 : j ∈ P3 then y₃.1 ⟨j, h3⟩ else 0
                have hs3 : ∑ j ∈ P3, g j = t.1 := by
                  trans ∑ a : ↥P3, y₃.1 a
                  · rw [← Finset.sum_coe_sort P3]
                    refine Finset.sum_congr rfl fun a _ => by
                      have hnot1 : a.1 ∉ P1 := Finset.disjoint_right.mp hdisj13 a.2
                      have hnot2 : a.1 ∉ P2 := Finset.disjoint_right.mp hdisj23 a.2
                      simp [g, hnot1, hnot2]
                  · exact y₃.2
                have hsig : ∀ {t' : Fin (min x z + 1)} (ht : t' = t)
                    (p₁ : ∑ a : ↥P1, g a.1 = x - t'.1) (p₂ : ∑ a : ↥P2, g a.1 = z - t'.1)
                    (p₃ : ∑ a : ↥P3, g a.1 = t'.1),
                    (⟨t', (⟨fun a => g a.1, p₁⟩, ⟨fun a => g a.1, p₂⟩), ⟨fun a => g a.1, p₃⟩⟩ :
                      Σ s : Fin (min x z + 1),
                        ({y₁ : ↥P1 → ℕ // ∑ j, y₁ j = x - s.1} ×
                         {y₂ : ↥P2 → ℕ // ∑ j, y₂ j = z - s.1}) ×
                        {y₃ : ↥P3 → ℕ // ∑ j, y₃ j = s.1}) =
                    ⟨t, (y₁, y₂), y₃⟩ := by
                  intro t' ht p₁ p₂ p₃
                  subst ht
                  refine congrArg (Sigma.mk t') (Prod.ext (Prod.ext ?_ ?_) ?_)
                  · apply Subtype.ext; funext ⟨j, hj⟩; simp [g, hj]
                  · apply Subtype.ext; funext ⟨j, hj⟩
                    have hnot1 : j ∉ P1 := Finset.disjoint_right.mp hdisj12 hj
                    simp [g, hnot1, hj]
                  · apply Subtype.ext; funext ⟨j, hj⟩
                    have hnot1 : j ∉ P1 := Finset.disjoint_right.mp hdisj13 hj
                    have hnot2 : j ∉ P2 := Finset.disjoint_right.mp hdisj23 hj
                    simp [g, hnot1, hnot2, hj]
                exact hsig (Fin.ext hs3) _ _ _ }
          have hfin_part : ∀ (Q : Finset (Fin n)) (k : ℕ), Finite {y : ↥Q → ℕ // ∑ j, y j = k} := by
            intro Q k
            have hsub : ({y : ↥Q → ℕ | ∑ j, y j = k} : Set _) ⊆
                Set.pi Set.univ fun _ : ↥Q => Set.Iio (k + 1) := by
              intro y hy j _
              change y j < k + 1
              have hy' : ∑ i, y i = k := hy
              have hle := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              omega
            exact ((Set.Finite.pi fun _ => Set.finite_lt_nat _).subset hsub).to_subtype
          have _ : ∀ t : Fin (min x z + 1),
              Finite (({y₁ : ↥P1 → ℕ // ∑ j, y₁ j = x - t.1} ×
                {y₂ : ↥P2 → ℕ // ∑ j, y₂ j = z - t.1}) ×
                {y₃ : ↥P3 → ℕ // ∑ j, y₃ j = t.1}) := fun t => by
            have := hfin_part P1 (x - t.1)
            have := hfin_part P2 (z - t.1)
            have := hfin_part P3 t.1
            infer_instance
          change ((Nat.card {y : Fin n → ℕ // N.mulVec (fun j => (y j : ℤ)) = u} : ℕ) : ℝ≥0∞) = (c u : ℝ≥0∞)
          rw [Nat.card_congr eSigma, Nat.card_sigma]
          have hsum_eq : ∑ t : Fin (min x z + 1),
              Nat.card (({y₁ : ↥P1 → ℕ // ∑ j, y₁ j = x - t.1} ×
                {y₂ : ↥P2 → ℕ // ∑ j, y₂ j = z - t.1}) ×
                {y₃ : ↥P3 → ℕ // ∑ j, y₃ j = t.1}) = fNat x z := by
            dsimp only [fNat]
            rw [← Fin.sum_univ_eq_sum_range (fun t =>
              Nat.choose (x - t + P1.card - 1) (P1.card - 1) *
              Nat.choose (z - t + P2.card - 1) (P2.card - 1) *
              Nat.choose (t + P3.card - 1) (P3.card - 1)) (min x z + 1)]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Nat.card_prod, Nat.card_prod,
              card_finset_sum_eq P1 _ hp1, card_finset_sum_eq P2 _ hp2, card_finset_sum_eq P3 _ hp3]
          rw [hsum_eq]
          simp [c, hu0, hu1, x, z]
        let hlog : ℕ → ℕ → ℝ := fun x z => Real.log (fNat x z : ℝ)
        have hfcast : ∀ x z, (fNat x z : ℝ) =
            ∑ t ∈ Finset.range (min x z + 1),
              (Nat.choose (x - t + P1.card - 1) (P1.card - 1) : ℝ) *
              (Nat.choose (z - t + P2.card - 1) (P2.card - 1) : ℝ) *
              (Nat.choose (t + P3.card - 1) (P3.card - 1) : ℝ) := by
          intro x z; simp [fNat]
        have hh1 : ∀ x z, hlog (x + 1) z + hlog x (z + 1) ≤ hlog (x + 1) (z + 1) + hlog x z := by
          intro x z
          have p1 : (0 : ℝ) < (fNat (x + 1) z : ℝ) := by exact_mod_cast hfNat_pos (x + 1) z
          have p2 : (0 : ℝ) < (fNat x (z + 1) : ℝ) := by exact_mod_cast hfNat_pos x (z + 1)
          have p3 : (0 : ℝ) < (fNat (x + 1) (z + 1) : ℝ) := by exact_mod_cast hfNat_pos (x + 1) (z + 1)
          have p4 : (0 : ℝ) < (fNat x z : ℝ) := by exact_mod_cast hfNat_pos x z
          have hcb := lnat_cauchy_binet_1 P1.card P2.card P3.card hp1 hp2 hp3 x z
          simp only [← hfcast] at hcb
          have hl := Real.log_le_log (mul_pos p1 p2) hcb
          rw [Real.log_mul p1.ne' p2.ne', Real.log_mul p3.ne' p4.ne'] at hl
          exact hl
        have hh2 : ∀ x z, hlog (x + 2) (z + 1) + hlog x z ≤ hlog (x + 1) (z + 1) + hlog (x + 1) z := by
          intro x z
          have p1 : (0 : ℝ) < (fNat (x + 2) (z + 1) : ℝ) := by exact_mod_cast hfNat_pos (x + 2) (z + 1)
          have p2 : (0 : ℝ) < (fNat x z : ℝ) := by exact_mod_cast hfNat_pos x z
          have p3 : (0 : ℝ) < (fNat (x + 1) (z + 1) : ℝ) := by exact_mod_cast hfNat_pos (x + 1) (z + 1)
          have p4 : (0 : ℝ) < (fNat (x + 1) z : ℝ) := by exact_mod_cast hfNat_pos (x + 1) z
          have hcb := lnat_cauchy_binet_2 P1.card P2.card P3.card hp1 hp2 hp3 x z
          simp only [← hfcast] at hcb
          have hl := Real.log_le_log (mul_pos p1 p2) hcb
          rw [Real.log_mul p1.ne' p2.ne', Real.log_mul p3.ne' p4.ne'] at hl
          exact hl
        have hh3 : ∀ x z, hlog (x + 1) (z + 2) + hlog x z ≤ hlog (x + 1) (z + 1) + hlog x (z + 1) := by
          intro x z
          have p1 : (0 : ℝ) < (fNat (x + 1) (z + 2) : ℝ) := by exact_mod_cast hfNat_pos (x + 1) (z + 2)
          have p2 : (0 : ℝ) < (fNat x z : ℝ) := by exact_mod_cast hfNat_pos x z
          have p3 : (0 : ℝ) < (fNat (x + 1) (z + 1) : ℝ) := by exact_mod_cast hfNat_pos (x + 1) (z + 1)
          have p4 : (0 : ℝ) < (fNat x (z + 1) : ℝ) := by exact_mod_cast hfNat_pos x (z + 1)
          have hcb := lnat_cauchy_binet_3 P1.card P2.card P3.card hp1 hp2 hp3 x z
          simp only [← hfcast] at hcb
          have hl := Real.log_le_log (mul_pos p1 p2) hcb
          rw [Real.log_mul p1.ne' p2.ne', Real.log_mul p3.ne' p4.ne'] at hl
          exact hl
        let lam : Fin 2 → ℝ :=
          ![hlog ((b 0).toNat + 1) ((b 1).toNat + 1) - hlog (b 0).toNat ((b 1).toNat + 1),
            hlog (b 0).toNat ((b 1).toNat + 1) - hlog (b 0).toNat (b 1).toNat]
        refine weightedProduct_le_of_support_hyperplane _ w b hw hsum hmom c ?_ ?_ lam ?_ s
        · intro u hwu
          obtain ⟨hu0, hu1⟩ := hnn u hwu
          exact ⟨hfiber u hu0 hu1, by simp [c, hu0, hu1, hfNat_pos]⟩
        · exact ⟨hfiber b hb0 hb1, by simp [c, hb0, hb1, hfNat_pos]⟩
        · intro u hwu
          obtain ⟨hu0, hu1⟩ := hnn u hwu
          simp only [c, hu0, hu1, hb0, hb1, and_self, ↓reduceIte, Fin.sum_univ_two, lam,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          have hcu0 : ((u 0).toNat : ℝ) = (u 0 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hu0
          have hcu1 : ((u 1).toNat : ℝ) = (u 1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hu1
          have hcb0 : ((b 0).toNat : ℝ) = (b 0 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb0
          have hcb1 : ((b 1).toNat : ℝ) = (b 1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb1
          have hsup := lnat_support_hyperplane hlog hh1 hh2 hh3 (b 0).toNat (b 1).toNat (u 0).toNat (u 1).toNat
          rw [hcu0, hcu1, hcb0, hcb1] at hsup
          dsimp only [hlog] at hsup
          linarith

private lemma a2_rank2_case {n : ℕ} (N : Matrix (Fin 2) (Fin n) ℤ)
    (hcols : ∀ j : Fin n,
      (N 0 j = 0 ∧ N 1 j = 0) ∨
      (N 0 j = 1 ∧ N 1 j = 0) ∨ (N 0 j = -1 ∧ N 1 j = 0) ∨
      (N 0 j = 0 ∧ N 1 j = 1) ∨ (N 0 j = 0 ∧ N 1 j = -1) ∨
      (N 0 j = 1 ∧ N 1 j = 1) ∨ (N 0 j = -1 ∧ N 1 j = -1))
    (hrank2 : ∃ j₁ j₂ : Fin n, N 0 j₁ * N 1 j₂ - N 0 j₂ * N 1 j₁ ≠ 0)
    (w : (Fin 2 → ℤ) → ℝ) (b : Fin 2 → ℤ)
    (hw : ∀ u, 0 ≤ w u) (hsum : HasSum w 1)
    (hmom : ∀ i, HasSum (fun u : Fin 2 → ℤ => w u * (u i : ℝ)) (b i : ℝ)) :
    @ite ℝ≥0∞ (∃ u, 0 < w u ∧
        ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal = 0)
      (Classical.propDecidable _) 0
      (⨆ s : Finset (Fin 2 → ℤ), ∏ u ∈ s, ENNReal.rpow
        (({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal) (w u))
      ≤ ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = b} : Set _).encard.toENNReal := by
  classical
  by_cases hker : ∃ y₀ : Fin n → ℕ, y₀ ≠ 0 ∧ N.mulVec (fun j => (y₀ j : ℤ)) = 0
  · obtain ⟨y₀, hy₀, hky₀⟩ := hker
    refine weightedProduct_le_of_finite _ _ _ _ fun hpos _ => ?_
    have hne_b : ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = b} : Set _).Nonempty := by
      refine a2_six_normal_cone N hcols b fun c₀ c₁ _ hact => ?_
      have h := hasSum_nonneg_linear w b hw hmom ![c₀, c₁] fun u hwu => by
        have hne : ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).Nonempty := by
          by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
          exact hpos u hwu (by simp [hem])
        obtain ⟨y, hy⟩ := hne
        have h0 := congr_fun hy 0
        have h1 := congr_fun hy 1
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← h0, ← h1,
          Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun j _ => ?_
        have hrew : c₀ * (N 0 j * (y j : ℤ)) + c₁ * (N 1 j * (y j : ℤ)) =
            (c₀ * N 0 j + c₁ * N 1 j) * (y j : ℤ) := by ring
        rw [hrew]
        exact mul_nonneg (hact j) (Int.natCast_nonneg _)
      simpa [Fin.sum_univ_two] using h
    rw [fiber_infinite_of_ker N y₀ hy₀ hky₀ b hne_b]
    exact le_top
  · push Not at hker
    -- No zero col, no opposite cols, no triple with sum 0!
    have hno0 : ∀ j : Fin n, ¬ (N 0 j = 0 ∧ N 1 j = 0) := by
      intro j ⟨h0, h1⟩
      have h := hker (fun k => if k = j then 1 else 0) (by
        intro hz; have := congr_fun hz j; simp at this)
      apply h; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, h0, h1]
    have hno_opp : ∀ j₁ j₂ : Fin n, ¬ (N 0 j₁ + N 0 j₂ = 0 ∧ N 1 j₁ + N 1 j₂ = 0) := by
      intro j₁ j₂ ⟨h0, h1⟩
      have hne : j₁ ≠ j₂ := by
        intro heq; subst heq; exact hno0 j₁ ⟨by omega, by omega⟩
      have h := hker (fun k => (if k = j₁ then 1 else 0) + (if k = j₂ then 1 else 0)) (by
        intro hz; have := congr_fun hz j₁; simp at this)
      apply h; ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, h0, h1]
    have hno_tri : ∀ j₁ j₂ j₃ : Fin n,
        ¬ (N 0 j₁ + N 0 j₂ + N 0 j₃ = 0 ∧ N 1 j₁ + N 1 j₂ + N 1 j₃ = 0) := by
      intro j₁ j₂ j₃ ⟨h0, h1⟩
      have h := hker (fun k => (if k = j₁ then 1 else 0) + (if k = j₂ then 1 else 0) +
          (if k = j₃ then 1 else 0)) (by
        intro hz; have := congr_fun hz j₁; simp at this)
      apply h; ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, h0, h1]
    -- Helper to apply a GL₂(ℤ) matrix L (with inverse C) that maps all columns into {(1,0),(0,1),(1,1)}
    have hgl : ∀ (L C : Matrix (Fin 2) (Fin 2) ℤ), L * C = 1 → C * L = 1 →
        (∀ j : Fin n,
          ((L * N) 0 j = 1 ∧ (L * N) 1 j = 0) ∨
          ((L * N) 0 j = 0 ∧ (L * N) 1 j = 1) ∨
          ((L * N) 0 j = 1 ∧ (L * N) 1 j = 1)) →
        @ite ℝ≥0∞ (∃ u, 0 < w u ∧
            ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal = 0)
          (Classical.propDecidable _) 0
          (⨆ s : Finset (Fin 2 → ℤ), ∏ u ∈ s, ENNReal.rpow
            (({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal) (w u))
          ≤ ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = b} : Set _).encard.toENNReal := by
      intro L C hLC hCL hLN
      have hMN : N = C * (L * N) := by rw [← Matrix.mul_assoc, hCL, Matrix.one_mul]
      have hdetL : L 0 0 * L 1 1 - L 0 1 * L 1 0 ≠ 0 := by
        have h := congr_arg Matrix.det hLC
        rw [Matrix.det_mul, Matrix.det_one, Matrix.det_fin_two] at h
        intro h0; rw [h0, zero_mul] at h; norm_num at h
      have hrank' : ∃ j₁ j₂ : Fin n,
          (L * N) 0 j₁ * (L * N) 1 j₂ - (L * N) 0 j₂ * (L * N) 1 j₁ ≠ 0 := by
        obtain ⟨j₁, j₂, hd⟩ := hrank2
        refine ⟨j₁, j₂, ?_⟩
        have hmul : (L * N) 0 j₁ * (L * N) 1 j₂ - (L * N) 0 j₂ * (L * N) 1 j₁ =
            (L 0 0 * L 1 1 - L 0 1 * L 1 0) * (N 0 j₁ * N 1 j₂ - N 0 j₂ * N 1 j₁) := by
          simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [hmul]
        exact mul_ne_zero hdetL hd
      exact matrix_transport N (L * N) C L hMN hLC
        (positive_cone_rank2_case (L * N) hLN hrank') w b hw hsum hmom
    -- Choose one of the 6 maximal pointed cones in A₂!
    by_cases hm1 : ∃ j, N 0 j = -1 ∧ N 1 j = 0
    · obtain ⟨jm1, hjm1⟩ := hm1
      by_cases hm2 : ∃ j, N 0 j = 0 ∧ N 1 j = -1
      · obtain ⟨jm2, hjm2⟩ := hm2
        -- Cone 2: {(-1,0), (0,-1), (-1,-1)}, L = -1
        refine hgl (-1) (-1) (by ext i j; fin_cases i <;> fin_cases j <;> decide)
          (by ext i j; fin_cases i <;> fin_cases j <;> decide) fun j => ?_
        rcases hcols j with h | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exact absurd h (hno0 j)
        · exact absurd ⟨by omega, by omega⟩ (hno_opp j jm1)
        · left; simp [a, b]
        · exact absurd ⟨by omega, by omega⟩ (hno_opp j jm2)
        · right; left; simp [a, b]
        · exact absurd ⟨by omega, by omega⟩ (hno_tri jm1 jm2 j)
        · right; right; simp [a, b]
      · -- No (0, -1). Check if (-1, -1) appears!
        by_cases hm12 : ∃ j, N 0 j = -1 ∧ N 1 j = -1
        · obtain ⟨jm12, hjm12⟩ := hm12
          -- Cone 4: {(-1,0), (0,1), (-1,-1)}, L = !![-1, 0; -1, 1], C = !![-1, 0; -1, 1]
          refine hgl !![-1, 0; -1, 1] !![-1, 0; -1, 1]
            (by ext i j; fin_cases i <;> fin_cases j <;> decide)
            (by ext i j; fin_cases i <;> fin_cases j <;> decide) fun j => ?_
          rcases hcols j with h | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact absurd h (hno0 j)
          · exact absurd ⟨by omega, by omega⟩ (hno_opp j jm1)
          · right; right; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
          · right; left; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
          · exact absurd ⟨j, a, b⟩ hm2
          · exact absurd ⟨by omega, by omega⟩ (hno_opp j jm12)
          · left; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
        · -- Cone 5: {(-1,0), (0,1), (1,1)}, L = !![-1, 1; 0, 1], C = !![-1, 1; 0, 1]
          refine hgl !![-1, 1; 0, 1] !![-1, 1; 0, 1]
            (by ext i j; fin_cases i <;> fin_cases j <;> decide)
            (by ext i j; fin_cases i <;> fin_cases j <;> decide) fun j => ?_
          rcases hcols j with h | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact absurd h (hno0 j)
          · exact absurd ⟨by omega, by omega⟩ (hno_opp j jm1)
          · left; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
          · right; right; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
          · exact absurd ⟨j, a, b⟩ hm2
          · right; left; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
          · exact absurd ⟨j, a, b⟩ hm12
    · -- No (-1, 0)!
      by_cases hm2 : ∃ j, N 0 j = 0 ∧ N 1 j = -1
      · obtain ⟨jm2, hjm2⟩ := hm2
        by_cases hm12 : ∃ j, N 0 j = -1 ∧ N 1 j = -1
        · obtain ⟨jm12, hjm12⟩ := hm12
          -- Cone 6: {(1,0), (0,-1), (-1,-1)}, L = !![1, -1; 0, -1], C = !![1, -1; 0, -1]
          refine hgl !![1, -1; 0, -1] !![1, -1; 0, -1]
            (by ext i j; fin_cases i <;> fin_cases j <;> decide)
            (by ext i j; fin_cases i <;> fin_cases j <;> decide) fun j => ?_
          rcases hcols j with h | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact absurd h (hno0 j)
          · left; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
          · exact absurd ⟨j, a, b⟩ hm1
          · exact absurd ⟨by omega, by omega⟩ (hno_opp j jm2)
          · right; right; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
          · exact absurd ⟨by omega, by omega⟩ (hno_opp j jm12)
          · right; left; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
        · -- Cone 3: {(1,0), (0,-1), (1,1)}, L = !![1, 0; 1, -1], C = !![1, 0; 1, -1]
          refine hgl !![1, 0; 1, -1] !![1, 0; 1, -1]
            (by ext i j; fin_cases i <;> fin_cases j <;> decide)
            (by ext i j; fin_cases i <;> fin_cases j <;> decide) fun j => ?_
          rcases hcols j with h | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact absurd h (hno0 j)
          · right; right; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
          · exact absurd ⟨j, a, b⟩ hm1
          · exact absurd ⟨by omega, by omega⟩ (hno_opp j jm2)
          · right; left; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
          · left; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
          · exact absurd ⟨j, a, b⟩ hm12
      · -- No (-1,0) and no (0,-1)! Check if (-1,-1) appears:
        by_cases hm12 : ∃ j, N 0 j = -1 ∧ N 1 j = -1
        · obtain ⟨jm12, hjm12⟩ := hm12
          -- Cannot have BOTH (1,0) and (0,1) (would form triple with (-1,-1)!)
          by_cases hp1 : ∃ j, N 0 j = 1 ∧ N 1 j = 0
          · obtain ⟨jp1, hjp1⟩ := hp1
            -- Cone 6: {(1,0), (-1,-1)} (no (0,1)!), L = !![1, -1; 0, -1]
            refine hgl !![1, -1; 0, -1] !![1, -1; 0, -1]
              (by ext i j; fin_cases i <;> fin_cases j <;> decide)
              (by ext i j; fin_cases i <;> fin_cases j <;> decide) fun j => ?_
            rcases hcols j with h | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · exact absurd h (hno0 j)
            · left; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
            · exact absurd ⟨j, a, b⟩ hm1
            · exact absurd ⟨by omega, by omega⟩ (hno_tri jp1 j jm12)
            · exact absurd ⟨j, a, b⟩ hm2
            · exact absurd ⟨by omega, by omega⟩ (hno_opp j jm12)
            · right; left; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
          · -- Cone 4: {(0,1), (-1,-1)} (no (1,0)!), L = !![-1, 0; -1, 1]
            refine hgl !![-1, 0; -1, 1] !![-1, 0; -1, 1]
              (by ext i j; fin_cases i <;> fin_cases j <;> decide)
              (by ext i j; fin_cases i <;> fin_cases j <;> decide) fun j => ?_
            rcases hcols j with h | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · exact absurd h (hno0 j)
            · exact absurd ⟨j, a, b⟩ hp1
            · exact absurd ⟨j, a, b⟩ hm1
            · right; left; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
            · exact absurd ⟨j, a, b⟩ hm2
            · exact absurd ⟨by omega, by omega⟩ (hno_opp j jm12)
            · left; simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
        · -- Cone 1: {(1,0), (0,1), (1,1)}, L = 1!
          refine hgl 1 1 (by simp) (by simp) fun j => ?_
          rcases hcols j with h | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact absurd h (hno0 j)
          · left; simp [a, b]
          · exact absurd ⟨j, a, b⟩ hm1
          · right; left; simp [a, b]
          · exact absurd ⟨j, a, b⟩ hm2
          · right; right; simp [a, b]
          · exact absurd ⟨j, a, b⟩ hm12

private lemma rank2_case {n : ℕ} (N : Matrix (Fin 2) (Fin n) ℤ)
    (hpiv : ∃ pivot : Fin 2 ↪ Fin n, N.submatrix id pivot = 1)
    (htu : ∀ (k : ℕ) (rows : Fin k ↪ Fin 2) (cols : Fin k ↪ Fin n),
      (N.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ))
    (w : (Fin 2 → ℤ) → ℝ) (b : Fin 2 → ℤ)
    (hw : ∀ u, 0 ≤ w u) (hsum : HasSum w 1)
    (hmom : ∀ i, HasSum (fun u : Fin 2 → ℤ => w u * (u i : ℝ)) (b i : ℝ)) :
    @ite ℝ≥0∞ (∃ u, 0 < w u ∧
        ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal = 0)
      (Classical.propDecidable _) 0
      (⨆ s : Finset (Fin 2 → ℤ), ∏ u ∈ s, ENNReal.rpow
        (({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = u} : Set _).encard.toENNReal) (w u))
      ≤ ({y : Fin n → ℕ | N.mulVec (fun j => (y j : ℤ)) = b} : Set _).encard.toENNReal := by
  classical
  have hentry : ∀ (i : Fin 2) (j : Fin n), N i j = -1 ∨ N i j = 0 ∨ N i j = 1 := by
    intro i j
    have h := htu 1 ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩
      ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩
    simp only [Matrix.det_fin_one, Matrix.submatrix_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h
    exact h
  have hdet2 : ∀ (j₁ j₂ : Fin n), j₁ ≠ j₂ →
      N 0 j₁ * N 1 j₂ - N 0 j₂ * N 1 j₁ ∈ ({-1, 0, 1} : Set ℤ) := by
    intro j₁ j₂ hne
    let cols : Fin 2 ↪ Fin n := ⟨![j₁, j₂], fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hne]⟩
    have h := htu 2 (Function.Embedding.refl (Fin 2)) cols
    have hc0 : cols 0 = j₁ := rfl
    have hc1 : cols 1 = j₂ := rfl
    simpa [Matrix.det_fin_two, hc0, hc1] using h
  obtain ⟨piv, hpiv_eq⟩ := hpiv
  have hrank2 : ∃ j₁ j₂ : Fin n, N 0 j₁ * N 1 j₂ - N 0 j₂ * N 1 j₁ ≠ 0 := by
    refine ⟨piv 0, piv 1, ?_⟩
    have h00 : N 0 (piv 0) = 1 := by simpa using congr_fun (congr_fun hpiv_eq 0) 0
    have h01 : N 0 (piv 1) = 0 := by simpa using congr_fun (congr_fun hpiv_eq 0) 1
    have h10 : N 1 (piv 0) = 0 := by simpa using congr_fun (congr_fun hpiv_eq 1) 0
    have h11 : N 1 (piv 1) = 1 := by simpa using congr_fun (congr_fun hpiv_eq 1) 1
    rw [h00, h01, h10, h11]; norm_num
  by_cases hmixed : ∃ j : Fin n, N 0 j * N 1 j = -1
  · -- Flip row 1 via L = !![1, 0; 0, -1]!
    obtain ⟨jm, hjm⟩ := hmixed
    have hno_same : ∀ j : Fin n, N 0 j * N 1 j ≠ 1 := by
      intro j hj
      have hne : j ≠ jm := fun heq => by rw [heq] at hj; omega
      have hd := hdet2 j jm hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hentry 0 j with a | a | a <;> rcases hentry 1 j with b | b | b <;>
        rcases hentry 0 jm with c | c | c <;> rcases hentry 1 jm with d | d | d <;>
        simp [a, b, c, d] at hj hjm hd
    let D : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
    have hDD : D * D = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
    have hMN : N = D * (D * N) := by rw [← Matrix.mul_assoc, hDD, Matrix.one_mul]
    have hcols' : ∀ j : Fin n,
        ((D * N) 0 j = 0 ∧ (D * N) 1 j = 0) ∨
        ((D * N) 0 j = 1 ∧ (D * N) 1 j = 0) ∨ ((D * N) 0 j = -1 ∧ (D * N) 1 j = 0) ∨
        ((D * N) 0 j = 0 ∧ (D * N) 1 j = 1) ∨ ((D * N) 0 j = 0 ∧ (D * N) 1 j = -1) ∨
        ((D * N) 0 j = 1 ∧ (D * N) 1 j = 1) ∨ ((D * N) 0 j = -1 ∧ (D * N) 1 j = -1) := by
      intro j
      have hns := hno_same j
      rcases hentry 0 j with a | a | a <;> rcases hentry 1 j with b | b | b <;>
        simp [D, Matrix.mul_apply, Fin.sum_univ_two, a, b] at hns ⊢
    have hrank' : ∃ j₁ j₂ : Fin n,
        (D * N) 0 j₁ * (D * N) 1 j₂ - (D * N) 0 j₂ * (D * N) 1 j₁ ≠ 0 := by
      obtain ⟨j₁, j₂, hd⟩ := hrank2
      refine ⟨j₁, j₂, ?_⟩
      simp only [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      intro h0
      apply hd
      linarith
    exact matrix_transport N (D * N) D D hMN hDD (a2_rank2_case (D * N) hcols' hrank') w b hw hsum hmom
  · push Not at hmixed
    have hcols : ∀ j : Fin n,
        (N 0 j = 0 ∧ N 1 j = 0) ∨
        (N 0 j = 1 ∧ N 1 j = 0) ∨ (N 0 j = -1 ∧ N 1 j = 0) ∨
        (N 0 j = 0 ∧ N 1 j = 1) ∨ (N 0 j = 0 ∧ N 1 j = -1) ∨
        (N 0 j = 1 ∧ N 1 j = 1) ∨ (N 0 j = -1 ∧ N 1 j = -1) := by
      intro j
      have hm := hmixed j
      rcases hentry 0 j with a | a | a <;> rcases hentry 1 j with b | b | b <;>
        simp [a, b] at hm ⊢
    exact a2_rank2_case N hcols hrank2 w b hw hsum hmom

/-! ## Hypotheses for ranks r = 3 and r ≥ 4 -/

def H1 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin 3) (Fin n) ℤ),
    (∃ pivot : Fin 3 ↪ Fin n, M.submatrix id pivot = 1) →
    (∀ (k : ℕ) (rows : Fin k ↪ Fin 3) (cols : Fin k ↪ Fin n),
      (M.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ)) →
    ∀ (weight : (Fin 3 → ℤ) → ℝ) (b : Fin 3 → ℤ),
      (∀ a, 0 ≤ weight a) → HasSum weight 1 →
      (∀ i, HasSum (fun a : Fin 3 → ℤ => weight a * (a i : ℝ)) (b i : ℝ)) →
      @ite ℝ≥0∞ (∃ a, 0 < weight a ∧
          ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal = 0)
        (Classical.propDecidable _) 0
        (⨆ s : Finset (Fin 3 → ℤ), ∏ a ∈ s, ENNReal.rpow
          (({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal)
          (weight a))
        ≤ ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = b} : Set _).encard.toENNReal

def H2 : Prop :=
  ∀ (r n : ℕ), 4 ≤ r → ∀ (M : Matrix (Fin r) (Fin n) ℤ),
    (∃ pivot : Fin r ↪ Fin n, M.submatrix id pivot = 1) →
    (∀ (k : ℕ) (rows : Fin k ↪ Fin r) (cols : Fin k ↪ Fin n),
      (M.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ)) →
    ∀ (weight : (Fin r → ℤ) → ℝ) (b : Fin r → ℤ),
      (∀ a, 0 ≤ weight a) → HasSum weight 1 →
      (∀ i, HasSum (fun a : Fin r → ℤ => weight a * (a i : ℝ)) (b i : ℝ)) →
      @ite ℝ≥0∞ (∃ a, 0 < weight a ∧
          ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal = 0)
        (Classical.propDecidable _) 0
        (⨆ s : Finset (Fin r → ℤ), ∏ a ∈ s, ENNReal.rpow
          (({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal)
          (weight a))
        ≤ ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = b} : Set _).encard.toENNReal

theorem main : H1 → H2 → OMA.R_arxiv_2609_39917_R1.H2 := by
  intro h1 h2 m n _ M hU w b hw hsum hmom
  obtain ⟨N, C, L, piv, hMN, hLC, hNpiv, hNtu⟩ := unimodular_pivot_reduction M hU
  refine matrix_transport M N C L hMN hLC ?_ w b hw hsum hmom
  clear C L hMN hLC
  generalize (M.map fun x : ℤ => (x : ℚ)).rank = r at N piv hNpiv hNtu
  intro w' b' hw' hsum' hmom'
  match r with
  | 0 => exact rank0_case N w' b' hw' hsum'
  | 1 => exact rank1_case N ⟨piv, hNpiv⟩ hNtu w' b' hw' hsum' hmom'
  | 2 => exact rank2_case N ⟨piv, hNpiv⟩ hNtu w' b' hw' hsum' hmom'
  | 3 => exact h1 n N ⟨piv, hNpiv⟩ hNtu w' b' hw' hsum' hmom'
  | r' + 4 => exact h2 (r' + 4) n (by omega) N ⟨piv, hNpiv⟩ hNtu w' b' hw' hsum' hmom'

end OMA.R_arxiv_2609_39917_R1_H2_R1
