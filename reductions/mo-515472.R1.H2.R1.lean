import OMAReductions.R_mo_515472_R1

/-!
# Two Pascal triangles: the range `p ≥ n + 3` reduced to the existence of one transvection

Target: step `H2` of `reductions/mo-515472.R1.lean`. For `3 ≤ n` and a prime `p ≥ n + 3`, every
matrix of determinant one over `ZMod p` is a product of copies of the Pascal matrix `P` and `Pᵀ`.

The published argument for this range (MathOverflow 515472, answer of A. Smolensky) quotes a
theorem of Guralnick that rests on the classification of finite simple groups. This file replaces
it by a route through transvections `T(a, φ) = 1 + a φᵀ` (`φ · a = 0`), with `G` the generated
group and `e₀, …, e_{n-1}` the standard basis:

* `H1` (existence): for `n ≥ 5`, `G` contains some transvection. This is the open part. For
  `n = 3` and `n = 4` the file gives one: `(P (Pᵀ)⁻¹)²`, respectively `(P (Pᵀ)⁻¹)⁶`.
* `H2` (descent): a transvection in `G` gives the corner transvection `T(e_{n-1}, e₀)`.
  Sketch: let `k` be the first non-zero coordinate of `a`. If `φ · (P^m a) ≠ 0` for some `m`,
  conjugating `T(a, φ)` by a power of `T(P^{-m} a, φ P^m)` gives a transvection with centre
  `a - P^{-m} a`, whose first non-zero coordinate is later. Otherwise `a φᵀ` lies in an abelian
  block that `y ↦ P⁻¹ y P` preserves, and a binomial identity for `(y ↦ P⁻¹ y P - y)^J` on a
  pure tensor produces a non-zero multiple of `E_{n-1,0}`.
* `H3` (position): the corner transvection gives `T(e₀, u)` with `u₁ ≠ 0`.
  Sketch: with `m(t) = (1, t, t², …)` and `v(s)` the coefficients of `(x + s)^(n-1)`, conjugation
  by powers of `P` and `Pᵀ` gives `T(v(s), m(-s))` and `T(m(t), v(-t))`. For odd `n` conjugate the
  corner transvection by `T(v(-1), m(1))`. For even `n` conjugate `T(v(1), m(-1))` by a multiple
  of `T(m(-z), v(z))`, where `z` avoids the roots of a non-zero polynomial of degree `< p`.

`main` proves in full the last link: from `T(e₀, u)` with `u₁ ≠ 0` the group contains every matrix
of determinant one. The axes `w` with `T(e₀, w)` in `G` form a subspace that is stable under `P`
(conjugate by `Pᵀ`, which fixes `e₀`). `P - 1` moves the first non-zero coordinate one step up, so
the subspace is all of `{w | w₀ = 0}`. This gives every elementary transvection in row `0`, by
transposition in column `0`, by one more conjugation everywhere, and then all of `SL_n` by
Gaussian elimination.

The lemmas on rank-one perturbations of the identity are stated without `private`, so that proofs
of the steps can use them.
-/

namespace OMA.R_mo_515472_R1_H2_R1

open Matrix

/-! ### Rank-one perturbations of the identity -/

theorem one_add_vecMulVec_mul {n p : ℕ} (a φ b ψ : Fin n → ZMod p) :
    (1 + vecMulVec a φ) * (1 + vecMulVec b ψ) =
      1 + vecMulVec a φ + vecMulVec b ψ + (φ ⬝ᵥ b) • vecMulVec a ψ := by
  rw [add_mul, one_mul, mul_add, mul_one, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  abel

theorem one_add_vecMulVec_mul_same {n p : ℕ} (a φ ψ : Fin n → ZMod p) (h : φ ⬝ᵥ a = 0) :
    (1 + vecMulVec a φ) * (1 + vecMulVec a ψ) = 1 + vecMulVec a (φ + ψ) := by
  rw [one_add_vecMulVec_mul, h, zero_smul, add_zero, vecMulVec_add, add_assoc]

theorem one_add_vecMulVec_pow {n p : ℕ} (a φ : Fin n → ZMod p) (h : φ ⬝ᵥ a = 0) (k : ℕ) :
    (1 + vecMulVec a φ) ^ k = 1 + vecMulVec a ((k : ZMod p) • φ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, one_add_vecMulVec_mul_same _ _ _ (by rw [smul_dotProduct, h, smul_zero]),
      Nat.cast_succ, add_smul, one_smul]

theorem conj_one_add_vecMulVec {n p : ℕ} (g g' : Matrix (Fin n) (Fin n) (ZMod p))
    (h : g * g' = 1) (a φ : Fin n → ZMod p) :
    g * (1 + vecMulVec a φ) * g' = 1 + vecMulVec (g *ᵥ a) (φ ᵥ* g') := by
  rw [mul_add, mul_one, add_mul, h, mul_vecMulVec, vecMulVec_mul]

theorem one_add_vecMulVec_mulVec {n p : ℕ} (b ψ a : Fin n → ZMod p) :
    (1 + vecMulVec b ψ) *ᵥ a = a + (ψ ⬝ᵥ a) • b := by
  rw [add_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

theorem vecMul_one_add_vecMulVec {n p : ℕ} (φ b ψ : Fin n → ZMod p) :
    φ ᵥ* (1 + vecMulVec b ψ) = φ + (φ ⬝ᵥ b) • ψ := by
  rw [vecMul_add, vecMul_one, vecMul_vecMulVec]

theorem transpose_one_add_vecMulVec {n p : ℕ} (a φ : Fin n → ZMod p) :
    (1 + vecMulVec a φ)ᵀ = 1 + vecMulVec φ a := by
  rw [transpose_add, transpose_one, transpose_vecMulVec]

theorem single_ne {n p : ℕ} {i k : Fin n} (h : k ≠ i) (c : ZMod p) :
    (Pi.single i c : Fin n → ZMod p) k = 0 := by
  rw [Pi.single_apply, if_neg h]

/-! ### Membership rules in a submonoid -/

theorem smul_axis_mem {n p : ℕ} [Fact p.Prime] (G : Submonoid (Matrix (Fin n) (Fin n) (ZMod p)))
    {a φ : Fin n → ZMod p} (h : φ ⬝ᵥ a = 0) (hm : 1 + vecMulVec a φ ∈ G) (c : ZMod p) :
    1 + vecMulVec a (c • φ) ∈ G := by
  have hpow := G.pow_mem hm c.val
  rwa [one_add_vecMulVec_pow a φ h, ZMod.natCast_zmod_val] at hpow

theorem add_axis_mem {n p : ℕ} (G : Submonoid (Matrix (Fin n) (Fin n) (ZMod p)))
    {a φ ψ : Fin n → ZMod p} (h : φ ⬝ᵥ a = 0) (h1 : 1 + vecMulVec a φ ∈ G)
    (h2 : 1 + vecMulVec a ψ ∈ G) : 1 + vecMulVec a (φ + ψ) ∈ G := by
  rw [← one_add_vecMulVec_mul_same a φ ψ h]
  exact G.mul_mem h1 h2

theorem neg_axis_mem {n p : ℕ} [Fact p.Prime] (G : Submonoid (Matrix (Fin n) (Fin n) (ZMod p)))
    {a φ : Fin n → ZMod p} (h : φ ⬝ᵥ a = 0) (hm : 1 + vecMulVec a φ ∈ G) :
    1 + vecMulVec a (-φ) ∈ G := by
  have := smul_axis_mem G h hm (-1)
  rwa [neg_one_smul] at this

/-- Conjugating the transvection `1 + a φᵀ` by the transvection `1 + b ψᵀ`. -/
theorem conj_transvection_mem {n p : ℕ} [Fact p.Prime]
    (G : Submonoid (Matrix (Fin n) (Fin n) (ZMod p))) {a φ b ψ : Fin n → ZMod p}
    (hψb : ψ ⬝ᵥ b = 0) (h1 : 1 + vecMulVec a φ ∈ G) (h2 : 1 + vecMulVec b ψ ∈ G) :
    1 + vecMulVec (a + (ψ ⬝ᵥ a) • b) (φ - (φ ⬝ᵥ b) • ψ) ∈ G := by
  have hinv : (1 + vecMulVec b ψ) * (1 + vecMulVec b (-ψ)) = 1 := by
    rw [one_add_vecMulVec_mul_same b ψ (-ψ) hψb, add_neg_cancel, vecMulVec_zero, add_zero]
  have hmem := G.mul_mem (G.mul_mem h2 h1) (neg_axis_mem G hψb h2)
  rw [conj_one_add_vecMulVec _ _ hinv, one_add_vecMulVec_mulVec, vecMul_one_add_vecMulVec,
    smul_neg, ← sub_eq_add_neg] at hmem
  exact hmem

/-- Conjugation keeps the axis orthogonal to the centre. -/
theorem conj_transvection_dotProduct {n p : ℕ} {a φ b ψ : Fin n → ZMod p} (hψb : ψ ⬝ᵥ b = 0) :
    (φ - (φ ⬝ᵥ b) • ψ) ⬝ᵥ (a + (ψ ⬝ᵥ a) • b) = φ ⬝ᵥ a := by
  simp only [sub_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hψb]
  ring

/-- Conjugating the transvection `1 + a φᵀ` by an element of the monoid with an inverse in it. -/
theorem conj_mem {n p : ℕ} (G : Submonoid (Matrix (Fin n) (Fin n) (ZMod p)))
    {g g' : Matrix (Fin n) (Fin n) (ZMod p)} (hg : g ∈ G) (hg' : g' ∈ G) (h : g * g' = 1)
    {a φ : Fin n → ZMod p} (hm : 1 + vecMulVec a φ ∈ G) :
    1 + vecMulVec (g *ᵥ a) (φ ᵥ* g') ∈ G := by
  have hmem := G.mul_mem (G.mul_mem hg hm) hg'
  rwa [conj_one_add_vecMulVec g g' h] at hmem

theorem conj_dotProduct {n p : ℕ} {g g' : Matrix (Fin n) (Fin n) (ZMod p)} (h : g' * g = 1)
    (a φ : Fin n → ZMod p) : (φ ᵥ* g') ⬝ᵥ (g *ᵥ a) = φ ⬝ᵥ a := by
  rw [← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

/-- A submonoid of determinant-one matrices over `ZMod p` is closed under inverses. -/
theorem exists_inverse_mem {n p : ℕ} [Fact p.Prime]
    (G : Submonoid (Matrix (Fin n) (Fin n) (ZMod p))) (hdet : ∀ g ∈ G, g.det = 1)
    {g : Matrix (Fin n) (Fin n) (ZMod p)} (hg : g ∈ G) : ∃ g' ∈ G, g * g' = 1 ∧ g' * g = 1 := by
  have hunit : IsUnit g :=
    (Matrix.isUnit_iff_isUnit_det g).mpr (by rw [hdet g hg]; exact isUnit_one)
  obtain ⟨u, hu⟩ := hunit
  obtain ⟨k, hkpos, hk⟩ := (isOfFinOrder_of_finite u).exists_pow_eq_one
  have hgk : g ^ k = 1 := by
    rw [← hu, ← Units.val_pow_eq_pow_val, hk, Units.val_one]
  refine ⟨g ^ (k - 1), G.pow_mem hg _, ?_, ?_⟩
  · rw [← pow_succ', Nat.sub_add_cancel hkpos, hgk]
  · rw [← pow_succ, Nat.sub_add_cancel hkpos, hgk]

/-! ### The Pascal matrix -/

theorem pascal_above {n p : ℕ} (P : Matrix (Fin n) (Fin n) (ZMod p))
    (hP : ∀ i j, P i j = ((i.val.choose j.val : ℕ) : ZMod p)) {i j : Fin n} (h : i.val < j.val) :
    P i j = 0 := by
  rw [hP, Nat.choose_eq_zero_of_lt h, Nat.cast_zero]

theorem pascal_diag {n p : ℕ} (P : Matrix (Fin n) (Fin n) (ZMod p))
    (hP : ∀ i j, P i j = ((i.val.choose j.val : ℕ) : ZMod p)) (i : Fin n) : P i i = 1 := by
  rw [hP, Nat.choose_self, Nat.cast_one]

theorem pascal_det {n p : ℕ} (P : Matrix (Fin n) (Fin n) (ZMod p))
    (hP : ∀ i j, P i j = ((i.val.choose j.val : ℕ) : ZMod p)) : P.det = 1 := by
  have tri : P.IsLowerTriangular := by
    intro i j hij
    exact pascal_above P hP (show i.val < j.val from hij)
  rw [Matrix.det_of_isLowerTriangular _ tri]
  exact Finset.prod_eq_one fun i _ => pascal_diag P hP i

/-- Coordinates of `P v` up to the first index where `v` may be non-zero. -/
theorem pascal_mulVec_low {n p : ℕ} (P : Matrix (Fin n) (Fin n) (ZMod p))
    (hP : ∀ i j, P i j = ((i.val.choose j.val : ℕ) : ZMod p)) (y : Fin n → ZMod p) (m : ℕ)
    (hy : ∀ j : Fin n, j.val < m → y j = 0) (j : Fin n) (hj : j.val ≤ m) :
    (P *ᵥ y) j = y j := by
  change ∑ i, P j i * y i = y j
  rw [Finset.sum_eq_single j]
  · rw [pascal_diag P hP, one_mul]
  · intro i _ hij
    by_cases hi : i.val < m
    · rw [hy i hi, mul_zero]
    · have hlt : j.val < i.val := by
        have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
        omega
      rw [pascal_above P hP hlt, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The coordinate of `P v` just above the first index where `v` may be non-zero. -/
theorem pascal_mulVec_next {n p : ℕ} (P : Matrix (Fin n) (Fin n) (ZMod p))
    (hP : ∀ i j, P i j = ((i.val.choose j.val : ℕ) : ZMod p)) (y : Fin n → ZMod p) (m : ℕ)
    (hy : ∀ j : Fin n, j.val < m → y j = 0) (j i : Fin n) (hj : j.val = m + 1) (hi : i.val = m) :
    (P *ᵥ y) j = ((m + 1 : ℕ) : ZMod p) * y i + y j := by
  change ∑ k, P j k * y k = _
  rw [Fintype.sum_eq_add i j]
  · rw [pascal_diag P hP, one_mul, hP, hj, hi, Nat.choose_succ_self_right]
  · intro e
    rw [e] at hi
    omega
  · intro k hk
    by_cases hkm : k.val < m
    · rw [hy k hkm, mul_zero]
    · have hlt : j.val < k.val := by
        have h1 : k.val ≠ i.val := fun e => hk.1 (Fin.ext e)
        have h2 : k.val ≠ j.val := fun e => hk.2 (Fin.ext e)
        omega
      rw [pascal_above P hP hlt, zero_mul]

/-- A subspace stable under the Pascal matrix that contains a vector whose first non-zero
coordinate has index `k` contains every vector supported on the indices `≥ k`. -/
theorem flag_le_of_invariant {n p : ℕ} [Fact p.Prime] (hnp : n < p)
    (P : Matrix (Fin n) (Fin n) (ZMod p))
    (hP : ∀ i j, P i j = ((i.val.choose j.val : ℕ) : ZMod p))
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (hV : ∀ v ∈ V, P *ᵥ v ∈ V)
    (k : ℕ) (u : Fin n → ZMod p) (huV : u ∈ V)
    (hu : ∀ j : Fin n, j.val < k → u j = 0) (huk : ∀ j : Fin n, j.val = k → u j ≠ 0) :
    ∀ w : Fin n → ZMod p, (∀ j : Fin n, j.val < k → w j = 0) → w ∈ V := by
  have step : ∀ d : ℕ, ∃ y ∈ V, (∀ j : Fin n, j.val < k + d → y j = 0) ∧
      (∀ j : Fin n, j.val = k + d → y j ≠ 0) := by
    intro d
    induction d with
    | zero => exact ⟨u, huV, hu, huk⟩
    | succ d ih =>
      obtain ⟨y, hyV, hy0, hy1⟩ := ih
      refine ⟨P *ᵥ y - y, V.sub_mem (hV y hyV) hyV, ?_, ?_⟩
      · intro j hj
        rw [Pi.sub_apply, pascal_mulVec_low P hP y (k + d) hy0 j (by omega), sub_self]
      · intro j hj
        have hi : k + d < n := by
          have := j.isLt
          omega
        rw [Pi.sub_apply, pascal_mulVec_next P hP y (k + d) hy0 j ⟨k + d, hi⟩ (by omega) rfl,
          add_sub_cancel_right]
        refine mul_ne_zero ?_ (hy1 ⟨k + d, hi⟩ rfl)
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff (k + d + 1) p).mp h0
        have hle := Nat.le_of_dvd (by omega) hdvd
        have := j.isLt
        omega
  have span : ∀ d : ℕ, d + k ≤ n → ∀ w : Fin n → ZMod p,
      (∀ j : Fin n, j.val + d < n → w j = 0) → w ∈ V := by
    intro d
    induction d with
    | zero =>
      intro _ w hw
      have hw0 : w = 0 := funext fun j => hw j (by simp)
      rw [hw0]
      exact V.zero_mem
    | succ d ih =>
      intro hd w hw
      have hi : n - (d + 1) < n := by omega
      obtain ⟨y, hyV, hy0, hy1⟩ := step (n - (d + 1) - k)
      have hy1' : y ⟨n - (d + 1), hi⟩ ≠ 0 :=
        hy1 ⟨n - (d + 1), hi⟩ (by change n - (d + 1) = k + (n - (d + 1) - k); omega)
      have key : w - (w ⟨n - (d + 1), hi⟩ * (y ⟨n - (d + 1), hi⟩)⁻¹) • y ∈ V := by
        apply ih (by omega)
        intro j hj
        by_cases hje : j.val = n - (d + 1)
        · have hjeq : j = ⟨n - (d + 1), hi⟩ := Fin.ext hje
          rw [hjeq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy1',
            mul_one, sub_self]
        · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw j (by omega), hy0 j (by omega),
            mul_zero, sub_self]
      have hsplit : w = (w - (w ⟨n - (d + 1), hi⟩ * (y ⟨n - (d + 1), hi⟩)⁻¹) • y) +
          (w ⟨n - (d + 1), hi⟩ * (y ⟨n - (d + 1), hi⟩)⁻¹) • y := by
        rw [sub_add_cancel]
      rw [hsplit]
      exact V.add_mem key (V.smul_mem _ hyV)
  intro w hw
  by_cases hk : k ≤ n
  · exact span (n - k) (by omega) w fun j hj => hw j (by omega)
  · have hw0 : w = 0 := funext fun j => hw j (by have := j.isLt; omega)
    rw [hw0]
    exact V.zero_mem

/-! ### The monoid generated by the Pascal matrix and its transpose -/

theorem closure_det {n p : ℕ} (P : Matrix (Fin n) (Fin n) (ZMod p))
    (hP : ∀ i j, P i j = ((i.val.choose j.val : ℕ) : ZMod p)) :
    ∀ g ∈ Submonoid.closure ({P, Pᵀ} : Set (Matrix (Fin n) (Fin n) (ZMod p))), g.det = 1 := by
  intro g hg
  refine Submonoid.closure_induction (motive := fun B _ => B.det = 1) ?_ (by simp) ?_ hg
  · intro B hB
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
    rcases hB with h | h
    · rw [h]
      exact pascal_det P hP
    · rw [h, Matrix.det_transpose]
      exact pascal_det P hP
  · intro B C _ _ hB hC
    rw [Matrix.det_mul, hB, hC, one_mul]

theorem closure_transpose {n p : ℕ} (P : Matrix (Fin n) (Fin n) (ZMod p)) :
    ∀ g ∈ Submonoid.closure ({P, Pᵀ} : Set (Matrix (Fin n) (Fin n) (ZMod p))),
      gᵀ ∈ Submonoid.closure ({P, Pᵀ} : Set (Matrix (Fin n) (Fin n) (ZMod p))) := by
  intro g hg
  refine Submonoid.closure_induction
    (motive := fun B _ => Bᵀ ∈ Submonoid.closure ({P, Pᵀ} : Set _)) ?_ ?_ ?_ hg
  · intro B hB
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
    rcases hB with h | h
    · rw [h]
      exact Submonoid.subset_closure (by simp)
    · rw [h, Matrix.transpose_transpose]
      exact Submonoid.subset_closure (by simp)
  · rw [Matrix.transpose_one]
    exact Submonoid.one_mem _
  · intro B C _ _ hB hC
    rw [Matrix.transpose_mul]
    exact Submonoid.mul_mem _ hC hB

theorem closure_inverse {n p : ℕ} [Fact p.Prime] (P : Matrix (Fin n) (Fin n) (ZMod p))
    (hP : ∀ i j, P i j = ((i.val.choose j.val : ℕ) : ZMod p)) :
    ∀ g ∈ Submonoid.closure ({P, Pᵀ} : Set (Matrix (Fin n) (Fin n) (ZMod p))),
      ∃ g' ∈ Submonoid.closure ({P, Pᵀ} : Set (Matrix (Fin n) (Fin n) (ZMod p))),
        g * g' = 1 ∧ g' * g = 1 :=
  fun _ hg => exists_inverse_mem _ (closure_det P hP) hg

/-! ### From one transvection in row `0` to all of them -/

/-- If the group contains `1 + e₀ uᵀ` with `u₀ = 0` and `u₁ ≠ 0`, then it contains `1 + e₀ wᵀ` for
every `w` with `w₀ = 0`. -/
theorem row_transvections {n p : ℕ} [Fact p.Prime] (hnp : n < p)
    (P : Matrix (Fin n) (Fin n) (ZMod p))
    (hP : ∀ i j, P i j = ((i.val.choose j.val : ℕ) : ZMod p))
    (G : Submonoid (Matrix (Fin n) (Fin n) (ZMod p))) (hPT : Pᵀ ∈ G)
    (hinv : ∀ g ∈ G, ∃ g' ∈ G, g * g' = 1 ∧ g' * g = 1)
    (z : Fin n) (hz : z.val = 0) (u : Fin n → ZMod p) (hu0 : u z = 0)
    (hu1 : ∀ j : Fin n, j.val = 1 → u j ≠ 0)
    (hu : 1 + vecMulVec (Pi.single z 1) u ∈ G) :
    ∀ w : Fin n → ZMod p, w z = 0 → 1 + vecMulVec (Pi.single z 1) w ∈ G := by
  obtain ⟨Q, hQ, -, hQP⟩ := hinv _ hPT
  have hfix : Pᵀ *ᵥ (Pi.single z 1 : Fin n → ZMod p) = Pi.single z 1 := by
    funext i
    change ∑ j, Pᵀ i j * (Pi.single z 1 : Fin n → ZMod p) j = _
    rw [Finset.sum_eq_single z]
    · rw [Pi.single_eq_same, mul_one, transpose_apply, hP, hz]
      by_cases hiz : i = z
      · rw [hiz, Pi.single_eq_same, hz, Nat.choose_self, Nat.cast_one]
      · have hpos : 0 < i.val := Nat.pos_of_ne_zero fun e => hiz (Fin.ext (e.trans hz.symm))
        rw [Pi.single_eq_of_ne hiz, Nat.choose_eq_zero_of_lt hpos, Nat.cast_zero]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ z) h
  have hQe : Q *ᵥ (Pi.single z 1 : Fin n → ZMod p) = Pi.single z 1 := by
    calc Q *ᵥ (Pi.single z 1 : Fin n → ZMod p) = Q *ᵥ (Pᵀ *ᵥ Pi.single z 1) := by rw [hfix]
      _ = (Q * Pᵀ) *ᵥ Pi.single z 1 := by rw [mulVec_mulVec]
      _ = Pi.single z 1 := by rw [hQP, one_mulVec]
  let V : Submodule (ZMod p) (Fin n → ZMod p) :=
    { carrier := {w | w z = 0 ∧ 1 + vecMulVec (Pi.single z 1) w ∈ G}
      zero_mem' := ⟨rfl, by rw [vecMulVec_zero, add_zero]; exact G.one_mem⟩
      add_mem' := fun {a b} ha hb =>
        ⟨by rw [Pi.add_apply, ha.1, hb.1, add_zero],
          add_axis_mem G (by rw [dotProduct_single, ha.1, zero_mul]) ha.2 hb.2⟩
      smul_mem' := fun c {a} ha =>
        ⟨by rw [Pi.smul_apply, ha.1, smul_zero],
          smul_axis_mem G (by rw [dotProduct_single, ha.1, zero_mul]) ha.2 c⟩ }
  have hstab : ∀ v ∈ V, P *ᵥ v ∈ V := by
    intro v hv
    refine ⟨?_, ?_⟩
    · rw [pascal_mulVec_low P hP v 0 (fun j hj => absurd hj (Nat.not_lt_zero _)) z (by omega)]
      exact hv.1
    · have hmem := G.mul_mem (G.mul_mem hQ hv.2) hPT
      rwa [conj_one_add_vecMulVec Q Pᵀ hQP, hQe, vecMul_transpose] at hmem
  have hall := flag_le_of_invariant hnp P hP V hstab 1 u ⟨hu0, hu⟩
    (fun j hj => by
      have hjz : j = z := Fin.ext (by omega)
      rw [hjz]
      exact hu0) hu1
  intro w hw
  exact (hall w fun j hj => by
    have hjz : j = z := Fin.ext (by omega)
    rw [hjz]
    exact hw).2

/-! ### Elementary transvections -/

theorem transvection_eq_vecMulVec {n p : ℕ} (i j : Fin n) (c : ZMod p) :
    Matrix.transvection i j c = 1 + vecMulVec (Pi.single i 1) (Pi.single j c) := by
  rw [Matrix.transvection]
  congr 1
  ext a b
  rw [vecMulVec_apply, Matrix.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases ha : a = i
  · by_cases hb : b = j
    · rw [if_pos ⟨ha.symm, hb.symm⟩, if_pos ha, if_pos hb, one_mul]
    · rw [if_neg (fun h => hb h.2.symm), if_neg hb, mul_zero]
  · rw [if_neg (fun h => ha h.1.symm), if_neg ha, zero_mul]

/-- All row-`z` transvections, in a group closed under transposition, give every elementary
transvection. -/
theorem all_transvections {n p : ℕ} [Fact p.Prime]
    (G : Submonoid (Matrix (Fin n) (Fin n) (ZMod p))) (htr : ∀ g ∈ G, gᵀ ∈ G) (z : Fin n)
    (hrow : ∀ w : Fin n → ZMod p, w z = 0 → 1 + vecMulVec (Pi.single z 1) w ∈ G) :
    ∀ i j : Fin n, i ≠ j → ∀ c : ZMod p, Matrix.transvection i j c ∈ G := by
  have hcol : ∀ i : Fin n, i ≠ z → ∀ c : ZMod p,
      1 + vecMulVec (Pi.single i 1) (Pi.single z c) ∈ G := by
    intro i hi c
    have h := htr _ (hrow (Pi.single i c) (single_ne (Ne.symm hi) c))
    rw [transpose_one_add_vecMulVec] at h
    have heq : vecMulVec (Pi.single i c) (Pi.single z (1 : ZMod p)) =
        vecMulVec (Pi.single i 1) (Pi.single z c) := by
      ext a b
      simp only [vecMulVec_apply, Pi.single_apply]
      split_ifs <;> simp
    rwa [heq] at h
  intro i j hij c
  rw [transvection_eq_vecMulVec]
  by_cases hi : i = z
  · rw [hi]
    exact hrow _ (single_ne (hi ▸ hij) c)
  · by_cases hj : j = z
    · rw [hj]
      exact hcol i hi c
    · have hw0 : (Pi.single j (1 : ZMod p) : Fin n → ZMod p) z = 0 :=
        single_ne (Ne.symm hj) 1
      have hψb : (Pi.single j (1 : ZMod p) : Fin n → ZMod p) ⬝ᵥ Pi.single z 1 = 0 := by
        rw [dotProduct_single, hw0, zero_mul]
      have hconj := conj_transvection_mem G hψb (hcol i hi (-c)) (hrow (Pi.single j 1) hw0)
      have h1 : (Pi.single j (1 : ZMod p) : Fin n → ZMod p) ⬝ᵥ Pi.single i 1 = 0 := by
        rw [dotProduct_single, single_ne hij, zero_mul]
      have h2 : (Pi.single z (-c) : Fin n → ZMod p) ⬝ᵥ Pi.single z 1 = -c := by
        rw [single_dotProduct, Pi.single_eq_same, mul_one]
      rw [h1, zero_smul, add_zero, h2] at hconj
      have horth : ((Pi.single z (-c) : Fin n → ZMod p) - (-c) • Pi.single j 1) ⬝ᵥ
          Pi.single i 1 = 0 := by
        rw [dotProduct_single, mul_one, Pi.sub_apply, Pi.smul_apply, single_ne hi,
          single_ne hij, smul_zero, sub_zero]
      have hsum := add_axis_mem G horth hconj (hcol i hi c)
      have hax : ((Pi.single z (-c) : Fin n → ZMod p) - (-c) • Pi.single j 1) + Pi.single z c =
          Pi.single j c := by
        funext k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs <;> ring
      rwa [hax] at hsum

/-! ### Gaussian elimination -/

theorem transvection_mulVec_apply {n p : ℕ} (i j : Fin n) (c : ZMod p) (v : Fin n → ZMod p)
    (k : Fin n) :
    (Matrix.transvection i j c *ᵥ v) k = v k + if k = i then c * v j else 0 := by
  rw [transvection_eq_vecMulVec, one_add_vecMulVec_mulVec, single_dotProduct, Pi.add_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem diagonal_pair_eq {n p : ℕ} [Fact p.Prime] {i j : Fin n} (hij : i ≠ j) {a : ZMod p}
    (ha : a ≠ 0) :
    Matrix.diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1) =
      Matrix.transvection i j a * Matrix.transvection j i (-a⁻¹) * Matrix.transvection i j a *
        (Matrix.transvection i j (-1) * Matrix.transvection j i 1 *
          Matrix.transvection i j (-1)) := by
  apply Matrix.mulVec_injective
  funext v k
  simp only [← Matrix.mulVec_mulVec, transvection_mulVec_apply, Matrix.mulVec_diagonal]
  by_cases hki : k = i
  · rw [hki]
    simp only [hij, hij.symm, if_true, if_false]
    field_simp
    ring
  · by_cases hkj : k = j
    · rw [hkj]
      simp only [hij, hij.symm, if_true, if_false]
      field_simp
      ring
    · simp only [hki, hkj, if_false, add_zero, one_mul]

/-- A submonoid that contains every elementary transvection contains every matrix of
determinant one. -/
theorem mem_of_all_transvections {n p : ℕ} [Fact p.Prime] (hn : 0 < n)
    (G : Submonoid (Matrix (Fin n) (Fin n) (ZMod p)))
    (ht : ∀ i j : Fin n, i ≠ j → ∀ c : ZMod p, Matrix.transvection i j c ∈ G) :
    ∀ A : Matrix (Fin n) (Fin n) (ZMod p), A.det = 1 → A ∈ G := by
  intro A hA
  refine Matrix.diagonal_transvection_induction (fun M => M ∈ G) A ?_ ?_ ?_
  · intro D hD
    rw [hA, Matrix.det_diagonal] at hD
    have hne : ∀ k, D k ≠ 0 := by
      intro k hk
      have h0 : ∏ i, D i = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk
      rw [hD] at h0
      exact one_ne_zero h0
    have key : ∀ s : Finset (Fin n), (⟨0, hn⟩ : Fin n) ∉ s →
        Matrix.diagonal (fun k : Fin n =>
          if k = ⟨0, hn⟩ then (∏ j ∈ s, D j)⁻¹ else if k ∈ s then D k else 1) ∈ G := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        have h1 : (fun k : Fin n => if k = ⟨0, hn⟩ then (∏ j ∈ (∅ : Finset (Fin n)), D j)⁻¹
            else if k ∈ (∅ : Finset (Fin n)) then D k else 1) = fun _ => 1 := by
          funext k
          simp
        rw [h1, Matrix.diagonal_one]
        exact G.one_mem
      | insert j s hjs ih =>
        intro hzs
        have hjz : (⟨0, hn⟩ : Fin n) ≠ j := fun e => hzs (e ▸ Finset.mem_insert_self j s)
        have hzs' : (⟨0, hn⟩ : Fin n) ∉ s := fun h => hzs (Finset.mem_insert_of_mem h)
        have hpair : Matrix.diagonal (fun k : Fin n =>
            if k = ⟨0, hn⟩ then (D j)⁻¹ else if k = j then ((D j)⁻¹)⁻¹ else 1) ∈ G := by
          rw [diagonal_pair_eq hjz (inv_ne_zero (hne j))]
          exact G.mul_mem
            (G.mul_mem (G.mul_mem (ht _ _ hjz _) (ht _ _ hjz.symm _)) (ht _ _ hjz _))
            (G.mul_mem (G.mul_mem (ht _ _ hjz _) (ht _ _ hjz.symm _)) (ht _ _ hjz _))
        have hmul : Matrix.diagonal (fun k : Fin n =>
            if k = ⟨0, hn⟩ then (∏ i ∈ insert j s, D i)⁻¹
              else if k ∈ insert j s then D k else 1) =
            Matrix.diagonal (fun k : Fin n =>
              if k = ⟨0, hn⟩ then (∏ i ∈ s, D i)⁻¹ else if k ∈ s then D k else 1) *
            Matrix.diagonal (fun k : Fin n =>
              if k = ⟨0, hn⟩ then (D j)⁻¹ else if k = j then ((D j)⁻¹)⁻¹ else 1) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          funext k
          by_cases hkz : k = ⟨0, hn⟩
          · rw [if_pos hkz, if_pos hkz, if_pos hkz, Finset.prod_insert hjs, mul_inv, mul_comm]
          · by_cases hkj : k = j
            · rw [if_neg hkz, if_neg hkz, if_neg hkz, if_pos hkj,
                if_pos (hkj ▸ Finset.mem_insert_self j s), if_neg (hkj ▸ hjs), inv_inv, one_mul,
                hkj]
            · rw [if_neg hkz, if_neg hkz, if_neg hkz, if_neg hkj, mul_one]
              by_cases hks : k ∈ s
              · rw [if_pos hks, if_pos (Finset.mem_insert_of_mem hks)]
              · rw [if_neg hks, if_neg fun h => (Finset.mem_insert.mp h).elim hkj hks]
        rw [hmul]
        exact G.mul_mem (ih hzs') hpair
    have hfinal := key (Finset.univ.erase ⟨0, hn⟩) (Finset.notMem_erase _ _)
    have hD' : (fun k : Fin n =>
        if k = ⟨0, hn⟩ then (∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), D j)⁻¹
          else if k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n) then D k else 1) = D := by
      funext k
      by_cases hk : k = ⟨0, hn⟩
      · rw [if_pos hk, hk]
        symm
        apply eq_inv_of_mul_eq_one_left
        rw [Finset.mul_prod_erase _ _ (Finset.mem_univ _), hD]
      · rw [if_neg hk, if_pos (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)]
    rw [hD'] at hfinal
    exact hfinal
  · intro t
    exact ht t.i t.j t.hij t.c
  · intro B C hB hC
    exact G.mul_mem hB hC

/-! ### The group generated by the Pascal matrix and its transpose -/

/-- The last link of the reduction, proved in full: a transvection `1 + e₀ uᵀ` with `u₀ = 0`
and `u₁ ≠ 0` in the group generated by `P` and `Pᵀ` forces the group to be all of `SL_n`. -/
theorem mem_of_row_transvection {n p : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hnp : n < p)
    (P : Matrix (Fin n) (Fin n) (ZMod p))
    (hP : ∀ i j, P i j = ((i.val.choose j.val : ℕ) : ZMod p))
    (G : Submonoid (Matrix (Fin n) (Fin n) (ZMod p))) (hG : G = Submonoid.closure {P, Pᵀ})
    (u : Fin n → ZMod p) (hu0 : ∀ j : Fin n, j.val = 0 → u j = 0)
    (hu1 : ∃ j : Fin n, j.val = 1 ∧ u j ≠ 0)
    (hu : 1 + vecMulVec (fun i : Fin n => if i.val = 0 then (1 : ZMod p) else 0) u ∈ G) :
    ∀ A : Matrix (Fin n) (Fin n) (ZMod p), A.det = 1 → A ∈ G := by
  subst hG
  have hPTmem : Pᵀ ∈ Submonoid.closure ({P, Pᵀ} : Set (Matrix (Fin n) (Fin n) (ZMod p))) :=
    Submonoid.subset_closure (by simp)
  have hz0 : (fun i : Fin n => if i.val = 0 then (1 : ZMod p) else 0) =
      Pi.single (⟨0, by omega⟩ : Fin n) 1 := by
    funext i
    rw [Pi.single_apply]
    by_cases hi : i.val = 0
    · rw [if_pos hi, if_pos (Fin.ext hi)]
    · rw [if_neg hi, if_neg fun e => hi (congrArg Fin.val e)]
  rw [hz0] at hu
  obtain ⟨o, ho, huo⟩ := hu1
  have hrow := row_transvections hnp P hP _ hPTmem (closure_inverse P hP)
    ⟨0, by omega⟩ rfl u (hu0 _ rfl)
    (fun j hj => by
      rw [show j = o from Fin.ext (hj.trans ho.symm)]
      exact huo) hu
  exact mem_of_all_transvections (by omega) _ (all_transvections _ (closure_transpose P) _ hrow)

/-! ### Explicit transvections for `n = 3` and `n = 4` -/

/-- For `n = 3` the square of `P (Pᵀ)⁻¹` is a transvection. -/
theorem exists_transvection_three {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (P : Matrix (Fin 3) (Fin 3) (ZMod p))
    (hP : ∀ i j, P i j = ((i.val.choose j.val : ℕ) : ZMod p)) :
    ∃ a φ : Fin 3 → ZMod p, a ≠ 0 ∧ φ ≠ 0 ∧ φ ⬝ᵥ a = 0 ∧
      1 + vecMulVec a φ ∈
        Submonoid.closure ({P, Pᵀ} : Set (Matrix (Fin 3) (Fin 3) (ZMod p))) := by
  have hPl : P = !![1, 0, 0; 1, 1, 0; 1, 2, 1] := by
    ext i j
    rw [hP]
    fin_cases i <;> fin_cases j <;> simp [Nat.choose]
  have hPmem : P ∈ Submonoid.closure ({P, Pᵀ} : Set (Matrix (Fin 3) (Fin 3) (ZMod p))) :=
    Submonoid.subset_closure (by simp)
  obtain ⟨Q, hQ, -, hQP⟩ := closure_inverse P hP Pᵀ (Submonoid.subset_closure (by simp))
  have hQl : Q = !![1, -1, 1; 0, 1, -2; 0, 0, 1] := by
    have h1 : Pᵀ * !![1, -1, 1; 0, 1, -2; 0, 0, 1] = 1 := by
      rw [hPl]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
    calc Q = Q * (Pᵀ * !![1, -1, 1; 0, 1, -2; 0, 0, 1]) := by rw [h1, mul_one]
      _ = !![1, -1, 1; 0, 1, -2; 0, 0, 1] := by rw [← mul_assoc, hQP, one_mul]
  have hM : P * Q * (P * Q) = 1 + vecMulVec ![0, 3, 3] ![0, -1, 1] := by
    rw [hQl, hPl]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, vecMulVec_apply]
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  refine ⟨![0, 3, 3], ![0, -1, 1], ?_, ?_, ?_, ?_⟩
  · intro h
    exact h3 (by simpa using congrFun h 1)
  · intro h
    exact one_ne_zero (α := ZMod p) (by simpa using congrFun h 2)
  · simp [dotProduct, Fin.sum_univ_succ]
  · rw [← hM]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hPmem hQ) (Submonoid.mul_mem _ hPmem hQ)

/-- For `n = 4` the sixth power of `P (Pᵀ)⁻¹` is a transvection. -/
theorem exists_transvection_four {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (P : Matrix (Fin 4) (Fin 4) (ZMod p))
    (hP : ∀ i j, P i j = ((i.val.choose j.val : ℕ) : ZMod p)) :
    ∃ a φ : Fin 4 → ZMod p, a ≠ 0 ∧ φ ≠ 0 ∧ φ ⬝ᵥ a = 0 ∧
      1 + vecMulVec a φ ∈
        Submonoid.closure ({P, Pᵀ} : Set (Matrix (Fin 4) (Fin 4) (ZMod p))) := by
  have hPl : P = !![1, 0, 0, 0; 1, 1, 0, 0; 1, 2, 1, 0; 1, 3, 3, 1] := by
    ext i j
    rw [hP]
    fin_cases i <;> fin_cases j <;> simp [Nat.choose]
  have hPmem : P ∈ Submonoid.closure ({P, Pᵀ} : Set (Matrix (Fin 4) (Fin 4) (ZMod p))) :=
    Submonoid.subset_closure (by simp)
  obtain ⟨Q, hQ, -, hQP⟩ := closure_inverse P hP Pᵀ (Submonoid.subset_closure (by simp))
  have hQl : Q = !![1, -1, 1, -1; 0, 1, -2, 3; 0, 0, 1, -3; 0, 0, 0, 1] := by
    have h1 : Pᵀ * !![1, -1, 1, -1; 0, 1, -2, 3; 0, 0, 1, -3; 0, 0, 0, 1] = 1 := by
      rw [hPl]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
    calc Q = Q * (Pᵀ * !![1, -1, 1, -1; 0, 1, -2, 3; 0, 0, 1, -3; 0, 0, 0, 1]) := by
          rw [h1, mul_one]
      _ = !![1, -1, 1, -1; 0, 1, -2, 3; 0, 0, 1, -3; 0, 0, 0, 1] := by
          rw [← mul_assoc, hQP, one_mul]
  have h1 : P * Q = !![1, -1, 1, -1; 1, 0, -1, 2; 1, 1, -2, 2; 1, 2, -2, 0] := by
    rw [hQl, hPl]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  have h2 : (!![1, -1, 1, -1; 1, 0, -1, 2; 1, 1, -2, 2; 1, 2, -2, 0] :
        Matrix (Fin 4) (Fin 4) (ZMod p)) *
      !![1, -1, 1, -1; 1, 0, -1, 2; 1, 1, -2, 2; 1, 2, -2, 0] =
      !![0, -2, 2, -1; 2, 2, -1, -3; 2, 1, 0, -3; 1, -3, 3, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  have h3 : (!![0, -2, 2, -1; 2, 2, -1, -3; 2, 1, 0, -3; 1, -3, 3, -1] :
        Matrix (Fin 4) (Fin 4) (ZMod p)) *
      !![1, -1, 1, -1; 1, 0, -1, 2; 1, 1, -2, 2; 1, 2, -2, 0] =
      !![-1, 0, 0, 0; 0, -9, 8, 0; 0, -8, 7, 0; 0, 0, 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  have h6 : (!![-1, 0, 0, 0; 0, -9, 8, 0; 0, -8, 7, 0; 0, 0, 0, -1] :
        Matrix (Fin 4) (Fin 4) (ZMod p)) *
      !![-1, 0, 0, 0; 0, -9, 8, 0; 0, -8, 7, 0; 0, 0, 0, -1] =
      1 + vecMulVec ![0, 16, 16, 0] ![0, 1, -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, vecMulVec_apply]
  have h16 : (16 : ZMod p) ≠ 0 := by
    have h2' : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have h4 := pow_ne_zero 4 h2'
    norm_num at h4
    exact h4
  have hmem : P * Q * (P * Q) * (P * Q) * (P * Q * (P * Q) * (P * Q)) ∈
      Submonoid.closure ({P, Pᵀ} : Set (Matrix (Fin 4) (Fin 4) (ZMod p))) := by
    have hPQ := Submonoid.mul_mem _ hPmem hQ
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hPQ hPQ) hPQ)
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ hPQ hPQ) hPQ)
  rw [h1, h2, h3, h6] at hmem
  refine ⟨![0, 16, 16, 0], ![0, 1, -1, 0], ?_, ?_, ?_, hmem⟩
  · intro h
    exact h16 (by simpa using congrFun h 1)
  · intro h
    exact one_ne_zero (α := ZMod p) (by simpa using congrFun h 1)
  · simp [dotProduct, Fin.sum_univ_succ]

/-! ### The reduction -/

/-- **Existence.** For `5 ≤ n` and a prime `p ≥ n + 3`, the monoid generated by the Pascal matrix
and its transpose over `ZMod p` contains a transvection `1 + a φᵀ` (`a ≠ 0`, `φ ≠ 0`,
`φ · a = 0`). (`main` settles `n = 3` and `n = 4` with explicit transvections.) -/
def H1 : Prop :=
  ∀ n p : ℕ, 5 ≤ n → n + 3 ≤ p → p.Prime →
    ∃ a φ : Fin n → ZMod p, a ≠ 0 ∧ φ ≠ 0 ∧ φ ⬝ᵥ a = 0 ∧
      1 + Matrix.vecMulVec a φ ∈ Submonoid.closure
        ({Matrix.of fun i j : Fin n => ((i.val.choose j.val : ℕ) : ZMod p),
          (Matrix.of fun i j : Fin n => ((i.val.choose j.val : ℕ) : ZMod p)).transpose} :
          Set (Matrix (Fin n) (Fin n) (ZMod p)))

/-- **Descent to the corner.** If that monoid `G` contains a transvection, then it contains the
elementary transvection `1 + E_{n-1,0}`. -/
def H2 : Prop :=
  ∀ n p : ℕ, 3 ≤ n → n + 3 ≤ p → p.Prime →
    ∀ G : Submonoid (Matrix (Fin n) (Fin n) (ZMod p)),
      G = Submonoid.closure
        ({Matrix.of fun i j : Fin n => ((i.val.choose j.val : ℕ) : ZMod p),
          (Matrix.of fun i j : Fin n => ((i.val.choose j.val : ℕ) : ZMod p)).transpose} :
          Set (Matrix (Fin n) (Fin n) (ZMod p))) →
      (∃ a φ : Fin n → ZMod p, a ≠ 0 ∧ φ ≠ 0 ∧ φ ⬝ᵥ a = 0 ∧ 1 + Matrix.vecMulVec a φ ∈ G) →
      ∀ i j : Fin n, i.val + 1 = n → j.val = 0 → Matrix.transvection i j (1 : ZMod p) ∈ G

/-- **Position.** If `G` contains the corner transvection `1 + E_{n-1,0}`, then it contains a
transvection `1 + e₀ uᵀ` with `u₀ = 0` and `u₁ ≠ 0`. -/
def H3 : Prop :=
  ∀ n p : ℕ, 3 ≤ n → n + 3 ≤ p → p.Prime →
    ∀ G : Submonoid (Matrix (Fin n) (Fin n) (ZMod p)),
      G = Submonoid.closure
        ({Matrix.of fun i j : Fin n => ((i.val.choose j.val : ℕ) : ZMod p),
          (Matrix.of fun i j : Fin n => ((i.val.choose j.val : ℕ) : ZMod p)).transpose} :
          Set (Matrix (Fin n) (Fin n) (ZMod p))) →
      (∀ i j : Fin n, i.val + 1 = n → j.val = 0 → Matrix.transvection i j (1 : ZMod p) ∈ G) →
      ∃ u : Fin n → ZMod p, (∀ j : Fin n, j.val = 0 → u j = 0) ∧
        (∃ j : Fin n, j.val = 1 ∧ u j ≠ 0) ∧
        1 + Matrix.vecMulVec (fun i : Fin n => if i.val = 0 then (1 : ZMod p) else 0) u ∈ G

theorem main : H1 → H2 → H3 → OMA.R_mo_515472_R1.H2 := by
  intro h1 h2 h3 n p hn hp pp _ A hA
  have : Fact p.Prime := ⟨pp⟩
  have hex : ∃ a φ : Fin n → ZMod p, a ≠ 0 ∧ φ ≠ 0 ∧ φ ⬝ᵥ a = 0 ∧
      1 + vecMulVec a φ ∈ Submonoid.closure
        ({Matrix.of fun i j : Fin n => ((i.val.choose j.val : ℕ) : ZMod p),
          (Matrix.of fun i j : Fin n => ((i.val.choose j.val : ℕ) : ZMod p)).transpose} :
          Set (Matrix (Fin n) (Fin n) (ZMod p))) := by
    by_cases h5 : 5 ≤ n
    · exact h1 n p h5 hp pp
    · have h34 : n = 3 ∨ n = 4 := by omega
      rcases h34 with rfl | rfl
      · exact exists_transvection_three (by omega) _ (fun _ _ => rfl)
      · exact exists_transvection_four (by omega) _ (fun _ _ => rfl)
  have hcorner := h2 n p hn hp pp _ rfl hex
  obtain ⟨u, hu0, hu1, hu⟩ := h3 n p hn hp pp _ rfl hcorner
  exact mem_of_row_transvection hn (by omega)
    (Matrix.of fun i j : Fin n => ((i.val.choose j.val : ℕ) : ZMod p)) (fun _ _ => rfl) _ rfl
    u hu0 hu1 hu A hA

end OMA.R_mo_515472_R1_H2_R1
