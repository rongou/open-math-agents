import OMAStatements.S_mo_312001
import Mathlib

-- Problem: mo-312001
-- Upstream: https://mathoverflow.net/questions/312001
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_312001
open OMA.S_mo_312001
open Matrix

theorem tensor_eq {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin n) (Fin m) ℤ) :
    tensorLatVec B D C = (B * (C.map Int.cast : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ) * D.transpose := by
  ext r c
  simp only [tensorLatVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    pureTensor, of_apply, Matrix.mul_apply, Matrix.map_apply, transpose_apply]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem kron_lat {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin n) (Fin m) ℤ)
    (i : Fin n) (j : Fin m) :
    latVec (kronBasis B D) (fun p => C p.1 p.2) (i,j) = tensorLatVec B D C i j := by
  simp only [latVec, kronBasis, Fintype.sum_prod_type, Matrix.kronecker_apply,
    tensorLatVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureTensor, of_apply]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem norm_eq {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin n) (Fin m) ℤ) :
    frobSqNorm (tensorLatVec B D C) = sqNorm (latVec (kronBasis B D) (fun p => C p.1 p.2)) := by
  simp only [frobSqNorm, sqNorm, Fintype.sum_prod_type, kron_lat]

theorem pure_norm {n m : ℕ} (u : Fin n → ℝ) (w : Fin m → ℝ) :
    frobSqNorm (pureTensor u w) = sqNorm u * sqNorm w := by
  simp only [frobSqNorm, pureTensor, of_apply, sqNorm, mul_pow, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_comm

theorem kron_gram {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) :
    gram (kronBasis B D) = kronBasis (gram B) (gram D) := by
  have ht : (kronBasis B D).transpose = kronBasis B.transpose D.transpose := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rfl
  unfold OMA.S_mo_312001.gram
  rw [ht]
  unfold kronBasis
  rw [Matrix.mul_kronecker_mul]

theorem kron_det {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) :
    (kronBasis B D).det = B.det ^ m * D.det ^ n := by
  simpa [kronBasis] using Matrix.det_kronecker B D

theorem tensor_pure {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (z : Fin n → ℤ) (w : Fin m → ℤ) :
    tensorLatVec B D (Matrix.of fun i j => z i * w j) =
      pureTensor (latVec B z) (latVec D w) := by
  ext i j
  simp only [tensorLatVec, pureTensor, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    of_apply, Int.cast_mul, latVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem entry_ne_zero {ι : Type*} {z : ι → ℤ} (hz : z ≠ 0) : ∃ i, z i ≠ 0 := by
  contrapose! hz
  funext i
  exact hz i

theorem pure_ne_zero {n m : ℕ} {z : Fin n → ℤ} {w : Fin m → ℤ}
    (hz : z ≠ 0) (hw : w ≠ 0) :
    (Matrix.of fun i j => z i * w j) ≠ 0 := by
  obtain ⟨i, hi⟩ := entry_ne_zero hz
  obtain ⟨j, hj⟩ := entry_ne_zero hw
  intro h
  have := congrFun (congrFun h i) j
  exact (mul_ne_zero hi hj) this

theorem coords_ne_zero {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℤ) (h : C ≠ 0) :
    (fun p : Fin n × Fin m => C p.1 p.2) ≠ 0 := by
  intro e
  apply h
  ext i j
  exact congrFun e (i,j)

theorem mat_ne_zero {n m : ℕ} (z : Fin n × Fin m → ℤ) (h : z ≠ 0) :
    (Matrix.of fun i j => z (i,j)) ≠ 0 := by
  intro e
  apply h
  funext ⟨i,j⟩
  exact congrFun (congrFun e i) j

theorem sq_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ sqNorm u := by
  exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem shortest_nonneg {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (μ : ℝ)
    (h : IsShortestSqNorm B μ) : 0 ≤ μ := by
  obtain ⟨z, _, rfl⟩ := h.2
  exact sq_nonneg _

theorem shortest_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (μ : ℝ)
    (hB : B.det ≠ 0) (h : IsShortestSqNorm B μ) : 0 < μ := by
  obtain ⟨z, hz, rfl⟩ := h.2
  have hne : latVec B z ≠ 0 := by
    intro e
    have e' : B *ᵥ (fun i => (z i : ℝ)) = 0 := e
    have hh := congrArg (fun v => B⁻¹ *ᵥ v) e'
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hh
    apply hz
    funext i
    have := congrFun hh i
    simpa using this
  obtain ⟨i, hi⟩ : ∃ i, latVec B z i ≠ 0 := by
    contrapose! hne
    exact funext hne
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

theorem upper_witness {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (μ ν : ℝ)
    (h : IsShortestSqNorm B μ) (g : IsShortestSqNorm D ν) :
    ∃ C : Matrix (Fin n) (Fin m) ℤ, C ≠ 0 ∧
      frobSqNorm (tensorLatVec B D C) = μ * ν := by
  obtain ⟨z,hz,ez⟩ := h.2
  obtain ⟨w,hw,ew⟩ := g.2
  exact ⟨Matrix.of fun i j => z i * w j, pure_ne_zero hz hw,
    by rw [tensor_pure, pure_norm, ez, ew]⟩

theorem shortest_upper {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (μ ν : ℝ)
    (h : IsShortestSqNorm B μ) (g : IsShortestSqNorm D ν) :
    (∃ C : Matrix (Fin n) (Fin m) ℤ, C ≠ 0 ∧
      frobSqNorm (tensorLatVec B D C) = μ * ν) ∧
    (∀ θ : ℝ, IsShortestSqNorm (kronBasis B D) θ → θ ≤ μ * ν) := by
  refine ⟨upper_witness B D μ ν h g, ?_⟩
  intro θ ht
  obtain ⟨C,hC,eC⟩ := upper_witness B D μ ν h g
  rw [norm_eq] at eC
  exact eC ▸ ht.1 _ (coords_ne_zero C hC)

theorem shortest_of_lower {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (μ ν : ℝ)
    (h : IsShortestSqNorm B μ) (g : IsShortestSqNorm D ν)
    (hl : ∀ C : Matrix (Fin n) (Fin m) ℤ, C ≠ 0 →
      μ * ν ≤ frobSqNorm (tensorLatVec B D C)) :
    IsShortestSqNorm (kronBasis B D) (μ * ν) := by
  constructor
  · intro z hz
    have hh := hl (Matrix.of fun i j => z (i,j)) (mat_ne_zero z hz)
    rwa [norm_eq] at hh
  · obtain ⟨C,hC,eC⟩ := upper_witness B D μ ν h g
    exact ⟨_,coords_ne_zero C hC, (norm_eq B D C).symm.trans eC⟩

theorem rank_one {m : ℕ} (B : Matrix (Fin 1) (Fin 1) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (μ ν : ℝ)
    (h : IsShortestSqNorm B μ) (g : IsShortestSqNorm D ν) :
    IsShortestSqNorm (kronBasis B D) (μ * ν) := by
  apply shortest_of_lower B D μ ν h g
  intro C hC
  let z : Fin 1 → ℤ := fun _ => 1
  let w : Fin m → ℤ := fun j => C 0 j
  have e : C = Matrix.of fun i j => z i * w j := by
    ext i j
    fin_cases i
    simp [z,w]
  have hz : z ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num [z] at this
  have hw : w ≠ 0 := by
    intro h
    apply hC
    rw [e, h]
    ext i j
    simp
  rw [e, tensor_pure, pure_norm]
  exact mul_le_mul (h.1 z hz) (g.1 w hw) (shortest_nonneg D ν g) (sq_nonneg _)


theorem lat_add {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (x y : ι → ℤ) (i : ι) :
    latVec D (x+y) i = latVec D x i + latVec D y i := by
  simp [latVec, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem lat_sub {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (x y : ι → ℤ) (i : ι) :
    latVec D (x-y) i = latVec D x i - latVec D y i := by
  simp [latVec, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem row_norm {m : ℕ} (B : Matrix (Fin 2) (Fin 2) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin 2) (Fin m) ℤ) :
    frobSqNorm (tensorLatVec B D C) =
    ∑ j, (OMA.S_mo_312001.gram B 0 0 * (latVec D (C 0) j)^2 +
      OMA.S_mo_312001.gram B 1 1 * (latVec D (C 1) j)^2 +
      2 * OMA.S_mo_312001.gram B 0 1 * latVec D (C 0) j * latVec D (C 1) j) := by
  have e (i : Fin 2) (j : Fin m) :
      tensorLatVec B D C i j = B i 0 * latVec D (C 0) j + B i 1 * latVec D (C 1) j := by
    simp only [tensorLatVec, Matrix.sum_apply, Matrix.smul_apply, pureTensor,
      of_apply, smul_eq_mul, Fin.sum_univ_two, latVec, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro k hk <;> ring
  simp only [frobSqNorm, e, Fin.sum_univ_two]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [OMA.S_mo_312001.gram, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two]
  ring

theorem row_decomp_pos {m : ℕ} (B : Matrix (Fin 2) (Fin 2) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin 2) (Fin m) ℤ) :
    frobSqNorm (tensorLatVec B D C) =
    (OMA.S_mo_312001.gram B 0 0 - OMA.S_mo_312001.gram B 0 1) * sqNorm (latVec D (C 0)) +
    (OMA.S_mo_312001.gram B 1 1 - OMA.S_mo_312001.gram B 0 1) * sqNorm (latVec D (C 1)) +
    OMA.S_mo_312001.gram B 0 1 * sqNorm (latVec D (C 0 + C 1)) := by
  rw [row_norm]
  simp only [sqNorm, Finset.mul_sum, ← Finset.sum_add_distrib, lat_add]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem row_decomp_neg {m : ℕ} (B : Matrix (Fin 2) (Fin 2) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin 2) (Fin m) ℤ) :
    frobSqNorm (tensorLatVec B D C) =
    (OMA.S_mo_312001.gram B 0 0 + OMA.S_mo_312001.gram B 0 1) * sqNorm (latVec D (C 0)) +
    (OMA.S_mo_312001.gram B 1 1 + OMA.S_mo_312001.gram B 0 1) * sqNorm (latVec D (C 1)) -
    OMA.S_mo_312001.gram B 0 1 * sqNorm (latVec D (C 0 - C 1)) := by
  rw [row_norm]
  simp only [sqNorm, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, lat_sub]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem sq_lat_zero {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) :
    sqNorm (latVec D 0) = 0 := by simp [sqNorm, latVec]

theorem row_nonzero {m : ℕ} (C : Matrix (Fin 2) (Fin m) ℤ) (h : C ≠ 0) :
    C 0 ≠ 0 ∨ C 1 ≠ 0 := by
  by_contra hh
  push Not at hh
  apply h
  ext i j
  fin_cases i
  · exact congrFun hh.1 j
  · exact congrFun hh.2 j

-- A weighted sum of three squared norms controls both the minimum and equality.
theorem weighted_bound (a b c μ X Y Z : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) (hac : 2*c ≤ a)
    (hm : 0 < μ)
    (hX : X = 0 ∨ μ ≤ X) (hY : Y = 0 ∨ μ ≤ Y) (hZ : Z = 0 ∨ μ ≤ Z)
    (hxy : μ ≤ X ∨ μ ≤ Y)
    (hx : X = 0 → μ ≤ Z) (hy : Y = 0 → μ ≤ Z) :
    a*μ ≤ (a-c)*X+(b-c)*Y+c*Z ∧
    ((a-c)*X+(b-c)*Y+c*Z = a*μ → X = 0 ∨ Y = 0 ∨ Z = 0) := by
  rcases hX with hx0|hx1
  · have hy1 : μ ≤ Y := hxy.resolve_left (by rw [hx0]; linarith)
    have hz1 := hx hx0
    constructor
    · rw [hx0]
      nlinarith [mul_nonneg (show 0 ≤ b-c by linarith) (sub_nonneg.mpr hy1),
        mul_nonneg hc (sub_nonneg.mpr hz1), mul_nonneg (sub_nonneg.mpr hab) hm.le]
    · exact fun _ => Or.inl hx0
  rcases hY with hy0|hy1
  · have hz1 := hy hy0
    constructor
    · rw [hy0]
      nlinarith [mul_nonneg (show 0 ≤ a-c by linarith) (sub_nonneg.mpr hx1),
        mul_nonneg hc (sub_nonneg.mpr hz1)]
    · exact fun _ => Or.inr (Or.inl hy0)
  rcases hZ with hz0|hz1
  · constructor
    · rw [hz0]
      nlinarith [mul_nonneg (show 0 ≤ a-c by linarith) (sub_nonneg.mpr hx1),
        mul_nonneg (show 0 ≤ b-c by linarith) (sub_nonneg.mpr hy1),
        mul_nonneg (show 0 ≤ b-2*c by linarith) hm.le]
    · exact fun _ => Or.inr (Or.inr hz0)
  have hlt : a*μ < (a-c)*X+(b-c)*Y+c*Z := by
    nlinarith [mul_nonneg (show 0 ≤ a-c by linarith) (sub_nonneg.mpr hx1),
      mul_nonneg (show 0 ≤ b-c by linarith) (sub_nonneg.mpr hy1),
      mul_nonneg hc (sub_nonneg.mpr hz1),
      mul_pos (show 0 < b-c by linarith) hm]
  exact ⟨hlt.le, fun h => (hlt.ne h.symm).elim⟩

theorem rank_two_rows {m : ℕ} (B : Matrix (Fin 2) (Fin 2) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (μ : ℝ)
    (ha : 0 < OMA.S_mo_312001.gram B 0 0)
    (hab : OMA.S_mo_312001.gram B 0 0 ≤ OMA.S_mo_312001.gram B 1 1)
    (hac : 2 * |OMA.S_mo_312001.gram B 0 1| ≤ OMA.S_mo_312001.gram B 0 0)
    (g : IsShortestSqNorm D μ) (hm : 0 < μ)
    (C : Matrix (Fin 2) (Fin m) ℤ) (hC : C ≠ 0) :
    OMA.S_mo_312001.gram B 0 0 * μ ≤ frobSqNorm (tensorLatVec B D C) ∧
    (frobSqNorm (tensorLatVec B D C) = OMA.S_mo_312001.gram B 0 0 * μ →
      ∃ (z : Fin 2 → ℤ) (w : Fin m → ℤ), C = Matrix.of fun i j => z i * w j) := by
  let a := OMA.S_mo_312001.gram B 0 0
  let b := OMA.S_mo_312001.gram B 1 1
  let c := OMA.S_mo_312001.gram B 0 1
  let N := fun z : Fin m → ℤ => sqNorm (latVec D z)
  have hN (z : Fin m → ℤ) : N z = 0 ∨ μ ≤ N z := by
    by_cases h : z = 0
    · left
      rw [h]
      exact sq_lat_zero D
    · exact Or.inr (g.1 z h)
  have hn (z : Fin m → ℤ) (h : N z = 0) : z = 0 := by
    by_contra hz
    have := g.1 z hz
    change μ ≤ N z at this
    linarith
  have hxy : μ ≤ N (C 0) ∨ μ ≤ N (C 1) := (row_nonzero C hC).imp (g.1 _) (g.1 _)
  have factor0 (h : C 0 = 0) : ∃ (z : Fin 2 → ℤ) (w : Fin m → ℤ),
      C = Matrix.of fun i j => z i * w j := by
    refine ⟨![0,1], C 1, ?_⟩
    ext i j
    fin_cases i
    · simpa using congrFun h j
    · simp
  have factor1 (h : C 1 = 0) : ∃ (z : Fin 2 → ℤ) (w : Fin m → ℤ),
      C = Matrix.of fun i j => z i * w j := by
    refine ⟨![1,0], C 0, ?_⟩
    ext i j
    fin_cases i
    · simp
    · simpa using congrFun h j
  change a * μ ≤ _ ∧ (_ = a * μ → _)
  by_cases hc : 0 ≤ c
  · have hac' : 2*c ≤ a := by simpa [a,c,abs_of_nonneg hc] using hac
    have hx : N (C 0) = 0 → μ ≤ N (C 0 + C 1) := by
      intro h
      have h0 := hn _ h
      rw [h0, zero_add]
      exact hxy.resolve_left (by rw [h]; linarith)
    have hy : N (C 1) = 0 → μ ≤ N (C 0 + C 1) := by
      intro h
      have h1 := hn _ h
      rw [h1, add_zero]
      exact hxy.resolve_right (by rw [h]; linarith)
    have q := weighted_bound a b c μ _ _ _ ha hab hc hac' hm
      (hN (C 0)) (hN (C 1)) (hN (C 0+C 1)) hxy hx hy
    have e : frobSqNorm (tensorLatVec B D C) =
      (a-c)*N (C 0)+(b-c)*N (C 1)+c*N (C 0+C 1) := row_decomp_pos B D C
    rw [e]
    refine ⟨q.1, fun h => ?_⟩
    rcases q.2 h with h0|h1|h2
    · exact factor0 (hn _ h0)
    · exact factor1 (hn _ h1)
    · have he := hn _ h2
      refine ⟨![1,-1], C 0, ?_⟩
      ext i j
      fin_cases i
      · simp
      · have hh := congrFun he j
        simp at hh ⊢
        linarith
  · have hc' : 0 ≤ -c := by linarith
    have hac' : 2*(-c) ≤ a := by simpa [a,c,abs_of_neg (lt_of_not_ge hc)] using hac
    have hx : N (C 0) = 0 → μ ≤ N (C 0 - C 1) := by
      intro h
      apply g.1
      rw [hn _ h, zero_sub, neg_ne_zero]
      rcases row_nonzero C hC with h0|h1
      · exact (h0 (hn _ h)).elim
      · exact h1
    have hy : N (C 1) = 0 → μ ≤ N (C 0 - C 1) := by
      intro h
      rw [hn _ h, sub_zero]
      exact hxy.resolve_right (by rw [h]; linarith)
    have q := weighted_bound a b (-c) μ _ _ _ ha hab hc' hac' hm
      (hN (C 0)) (hN (C 1)) (hN (C 0-C 1)) hxy hx hy
    have e : frobSqNorm (tensorLatVec B D C) =
      (a-(-c))*N (C 0)+(b-(-c))*N (C 1)+(-c)*N (C 0-C 1) := by
      rw [row_decomp_neg]
      dsimp [a,b,c,N]
      ring
    rw [e]
    refine ⟨q.1, fun h => ?_⟩
    rcases q.2 h with h0|h1|h2
    · exact factor0 (hn _ h0)
    · exact factor1 (hn _ h1)
    · have he := sub_eq_zero.mp (hn _ h2)
      refine ⟨![1,1], C 0, ?_⟩
      ext i j
      fin_cases i
      · simp
      · simpa using (congrFun he j).symm


theorem one_short : IsShortestSqNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
  constructor
  · intro z hz
    have h0 : z 0 ≠ 0 := by
      intro h
      apply hz
      funext i
      fin_cases i
      exact h
    have h1 : (z 0)^2 ≥ 1 := by
      rcases lt_or_gt_of_ne h0 with h|h
      · have hh : z 0 ≤ -1 := by omega
        nlinarith
      · have hh : 1 ≤ z 0 := by omega
        nlinarith
    have hr : (1 : ℝ) ≤ (z 0 : ℝ)^2 := by exact_mod_cast h1
    simpa [sqNorm, latVec, Matrix.one_apply, Fin.sum_univ_one] using hr
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have e := congrFun h (0 : Fin 1)
      norm_num at e
    · simp [sqNorm, latVec, Matrix.one_apply]

theorem rank_two_short (B : Matrix (Fin 2) (Fin 2) ℝ)
    (ha : 0 < OMA.S_mo_312001.gram B 0 0)
    (hab : OMA.S_mo_312001.gram B 0 0 ≤ OMA.S_mo_312001.gram B 1 1)
    (hac : 2 * |OMA.S_mo_312001.gram B 0 1| ≤ OMA.S_mo_312001.gram B 0 0) :
    IsShortestSqNorm B (OMA.S_mo_312001.gram B 0 0) := by
  constructor
  · intro z hz
    let w : Fin 1 → ℤ := fun _ => 1
    have hw : w ≠ 0 := by
      intro h
      have e := congrFun h 0
      norm_num [w] at e
    have q := (rank_two_rows B (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ha hab hac
      one_short zero_lt_one _ (pure_ne_zero hz hw)).1
    rw [tensor_pure, pure_norm] at q
    simpa [w, sqNorm, latVec, Fin.sum_univ_one, Matrix.one_apply, Fin.sum_univ_two] using q
  · refine ⟨![1,0], ?_, ?_⟩
    · intro h
      have e := congrFun h (0 : Fin 2)
      norm_num at e
    · simp [sqNorm, latVec, OMA.S_mo_312001.gram, Matrix.mul_apply, Fin.sum_univ_two, pow_two]

theorem dual_obstruction {n : ℕ} (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) :
    (1 : Matrix (Fin n) (Fin n) ℤ) ≠ 0 ∧
    tensorLatVec B (B⁻¹).transpose 1 = 1 ∧
    frobSqNorm (tensorLatVec B (B⁻¹).transpose 1) = (n : ℝ) ∧
    (∀ μ₁ μ₂ μ : ℝ, IsShortestSqNorm B μ₁ → IsShortestSqNorm (B⁻¹).transpose μ₂ →
      (n : ℝ) < μ₁ * μ₂ → IsShortestSqNorm (kronBasis B (B⁻¹).transpose) μ →
      μ < μ₁ * μ₂ ∧ ∀ (z₁ z₂ : Fin n → ℤ),
      (Matrix.of fun i j => z₁ i * z₂ j) ≠ 0 →
      μ < frobSqNorm (tensorLatVec B (B⁻¹).transpose (Matrix.of fun i j => z₁ i * z₂ j))) := by
  have hI : (1 : Matrix (Fin n) (Fin n) ℤ) ≠ 0 := by
    intro h
    let i : Fin n := ⟨0, by omega⟩
    have e := congrFun (congrFun h i) i
    norm_num [Matrix.one_apply] at e
  have eI : tensorLatVec B (B⁻¹).transpose 1 = 1 := by
    rw [tensor_eq, Matrix.transpose_transpose]
    have hmap : (1 : Matrix (Fin n) (Fin n) ℤ).map Int.cast = (1 : Matrix (Fin n) (Fin n) ℝ) :=
      Matrix.map_one _ (by simp) (by simp)
    rw [hmap, Matrix.mul_one, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB)]
  have en : frobSqNorm (tensorLatVec B (B⁻¹).transpose 1) = (n : ℝ) := by
    rw [eI]
    simp [frobSqNorm, Matrix.one_apply, apply_ite (fun x : ℝ => x^2)]
  refine ⟨hI,eI,en,?_⟩
  intro μ₁ μ₂ μ h₁ h₂ hlt hμ
  have hle := hμ.1 _ (coords_ne_zero _ hI)
  rw [← norm_eq, en] at hle
  have hlt' := lt_of_le_of_lt hle hlt
  refine ⟨hlt', ?_⟩
  intro z w hzw
  have hz : z ≠ 0 := by
    intro h
    apply hzw
    rw [h]
    ext i j
    simp
  have hw : w ≠ 0 := by
    intro h
    apply hzw
    rw [h]
    ext i j
    simp
  rw [tensor_pure, pure_norm]
  exact lt_of_lt_of_le hlt' (mul_le_mul (h₁.1 z hz) (h₂.1 w hw)
    (shortest_nonneg _ _ h₂) (sq_nonneg _))

theorem gram_det {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    (OMA.S_mo_312001.gram B).det = B.det ^ 2 := by
  simp [OMA.S_mo_312001.gram, Matrix.det_mul, Matrix.det_transpose, pow_two]

theorem maximal_small {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ)
    (hB : IsIntegralBasis B) (hsmall : (OMA.S_mo_312001.gram B).det < 4) :
    IsMaximalIntegral B := by
  refine ⟨hB, ?_⟩
  rintro ⟨M,K,hM,hInt,hEq,hK⟩
  classical
  choose L hL using hInt
  let A : Matrix ι ι ℤ := Matrix.of L
  have eA : OMA.S_mo_312001.gram M = A.map Int.cast := by
    ext i j
    exact hL i j
  have eDet : (OMA.S_mo_312001.gram M).det = (A.det : ℝ) := by
    rw [eA]
    exact ((Int.castRingHom ℝ).map_det A).symm
  have hPos : 0 < (A.det : ℝ) := by
    rw [← eDet, gram_det]
    positivity
  have hPosZ : 0 < A.det := by exact_mod_cast hPos
  have hGeZ : 1 ≤ A.det := by omega
  have hGe : (1 : ℝ) ≤ (A.det : ℝ) := by exact_mod_cast hGeZ
  have hu : (2 : ℝ) ≤ (K.det.natAbs : ℝ) := by exact_mod_cast (show 2 ≤ K.det.natAbs by omega)
  have hSq : (K.det.natAbs : ℝ)^2 = (K.det : ℝ)^2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  have hk4 : (4 : ℝ) ≤ (K.det : ℝ)^2 := by nlinarith
  have eK : (K.map (Int.cast : ℤ → ℝ)).det = (K.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det K).symm
  have e : (OMA.S_mo_312001.gram B).det = (A.det : ℝ) * (K.det : ℝ)^2 := by
    rw [gram_det, hEq, Matrix.det_mul, eK, mul_pow, ← gram_det, eDet]
  rw [e] at hsmall
  nlinarith [mul_nonneg (sub_nonneg.mpr hGe) (show 0 ≤ (K.det : ℝ)^2 by positivity)]

theorem maximal_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsMaximalIntegral (1 : Matrix ι ι ℝ) := by
  have e : OMA.S_mo_312001.gram (1 : Matrix ι ι ℝ) = 1 := by
    simp [OMA.S_mo_312001.gram]
  apply maximal_small
  · intro i j
    rw [e]
    by_cases h : i = j
    · exact ⟨1, by simp [Matrix.one_apply,h]⟩
    · exact ⟨0, by simp [h]⟩
  · rw [e, Matrix.det_one]
    norm_num

theorem kron_one (n m : ℕ) :
    kronBasis (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [kronBasis, Matrix.one_apply, Prod.mk.injEq, hi,hj]

theorem a2_gram_entries :
    OMA.S_mo_312001.gram basisA2 0 0 = 2 ∧
    OMA.S_mo_312001.gram basisA2 0 1 = 1 ∧
    OMA.S_mo_312001.gram basisA2 1 0 = 1 ∧
    OMA.S_mo_312001.gram basisA2 1 1 = 2 := by
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
  norm_num [OMA.S_mo_312001.gram, Matrix.mul_apply, Fin.sum_univ_two, basisA2]
  constructor
  · nlinarith
  constructor
  · nlinarith
  nlinarith

theorem a2_gram_det : (OMA.S_mo_312001.gram basisA2).det = 3 := by
  rw [Matrix.det_fin_two, a2_gram_entries.1, a2_gram_entries.2.1,
    a2_gram_entries.2.2.1, a2_gram_entries.2.2.2]
  norm_num

theorem a2_det_ne : basisA2.det ≠ 0 := by
  have e := a2_gram_det
  rw [gram_det] at e
  intro h
  simp [h] at e

theorem a2_maximal : IsMaximalIntegral basisA2 := by
  apply maximal_small
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, by simpa using a2_gram_entries.1⟩
    · exact ⟨1, by simpa using a2_gram_entries.2.1⟩
    · exact ⟨1, by simpa using a2_gram_entries.2.2.1⟩
    · exact ⟨2, by simpa using a2_gram_entries.2.2.2⟩
  · rw [a2_gram_det]
    norm_num


abbrev Four := Fin 2 × Fin 2

def changeK : Matrix Four Four ℤ :=
  Matrix.of fun i j => if j = (0,0) then (if i = (0,0) then 3 else -1)
    else if i = j then 1 else 0

noncomputable def changeD : Matrix Four Four ℝ :=
  Matrix.of fun i j => if j = (0,0) then 1/3 else if i = j then 1 else 0

theorem DK_eq : changeD * (changeK.map (Int.cast : ℤ → ℝ)) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [changeD, changeK, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

theorem K_det : changeK.det = 3 := by
  decide

theorem a2_gram_formula (i j : Fin 2) :
    OMA.S_mo_312001.gram basisA2 i j = if i = j then 2 else 1 := by
  fin_cases i <;> fin_cases j
  · simpa using a2_gram_entries.1
  · simpa using a2_gram_entries.2.1
  · simpa using a2_gram_entries.2.2.1
  · simpa using a2_gram_entries.2.2.2

theorem a2_tensor_not_maximal : ¬ IsMaximalIntegral (kronBasis basisA2 basisA2) := by
  intro h
  apply h.2
  let B := kronBasis basisA2 basisA2
  let M : Matrix Four Four ℝ := B * changeD
  have eB : B = M * changeK.map (Int.cast : ℤ → ℝ) := by
    dsimp [M]
    rw [Matrix.mul_assoc, DK_eq, Matrix.mul_one]
  have hBD : B.det ≠ 0 := by
    dsimp [B]
    rw [kron_det]
    exact mul_ne_zero (pow_ne_zero _ a2_det_ne) (pow_ne_zero _ a2_det_ne)
  have hMD : M.det ≠ 0 := by
    intro hh
    apply hBD
    rw [eB, Matrix.det_mul, hh, zero_mul]
  refine ⟨M,changeK,hMD,?_,eB,by rw [K_det]; decide⟩
  intro i j
  have eG : OMA.S_mo_312001.gram M =
      (changeD.transpose * kronBasis (OMA.S_mo_312001.gram basisA2)
        (OMA.S_mo_312001.gram basisA2)) * changeD := by
    dsimp [M, B, OMA.S_mo_312001.gram]
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc changeD.transpose,
      ← OMA.S_mo_312001.gram, kron_gram]
    rfl
  rw [eG]
  rcases i with ⟨i₁,i₂⟩
  rcases j with ⟨j₁,j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.transpose_apply,
      kronBasis, Matrix.kronecker_apply, a2_gram_formula, changeD, Matrix.of_apply] <;>
    norm_num
  all_goals first | (refine ⟨1, ?_⟩; norm_num; done) | (refine ⟨2, ?_⟩; norm_num; done) |
    (refine ⟨3, ?_⟩; norm_num; done) | (refine ⟨4, ?_⟩; norm_num)

end OMA.Aux_mo_312001

theorem OMA.solution : type_of% @OMA.S_mo_312001.main := by
  open OMA.S_mo_312001 OMA.Aux_mo_312001 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m B D C
    exact ⟨tensor_eq B D C, norm_eq B D C⟩
  · intro n m u w
    exact pure_norm u w
  · intro n m B D
    refine ⟨?_, kron_det B D⟩
    intro i₁ i₂ j₁ j₂
    rw [kron_gram]
    rfl
  · intro n m B D μ ν h g
    exact shortest_upper B D μ ν h g
  · intro m B D μ ν h g
    exact rank_one B D μ ν h g
  · intro m B D μ hB hD ha hab hac h
    have hshort := rank_two_short B ha hab hac
    have hm := shortest_pos D μ hD h
    refine ⟨hshort, shortest_of_lower B D _ μ hshort h ?_, ?_⟩
    · intro C hC
      exact (rank_two_rows B D μ ha hab hac h hm C hC).1
    · intro C hC
      exact (rank_two_rows B D μ ha hab hac h hm C hC).2
  · intro n hn B h
    exact dual_obstruction hn B h
  · intro n m
    refine ⟨maximal_one, ?_⟩
    rw [kron_one]
    exact maximal_one
  · exact ⟨a2_det_ne, a2_gram_entries.1, a2_gram_entries.2.1,
      a2_gram_entries.2.2.1, a2_gram_entries.2.2.2, a2_gram_det,
      a2_maximal, a2_tensor_not_maximal⟩
