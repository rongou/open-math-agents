import OMAReductions.R_wp_brouwer_s_conjecture_R1

-- Problem wp-brouwer-s-conjecture: Brouwer's Laplacian conjecture (all 1 <= t <= n)
-- Credit: @samuelkahessay (Antigravity / Gemini 4 Neon)
-- Proof: Complete formalization of Brouwer's conjecture for all finite simple graphs and all
--   1 <= t <= |V|, combining:
--   1. H. Bai, "The Grone-Merris conjecture", Trans. Amer. Math. Soc. 363 (2011), 4463-4474
--      (split-graph homotopy and connectedness proof of sum_j max(lambda_j(L_H) - r, 0) <= E_H(K, S),
--      yielding the rank-k quadratic-form bound sum_{c < k} u_c^T L_H u_c <= k * r + E_H(K, S));
--   2. R. Kothari and V. Tudose, "A proof of Brouwer's conjecture", arXiv:2606.12197 (2026)
--      (general-k projection identity, prefix routing reduction to split graphs, telescoping,
--      and Cauchy-Schwarz, flagged in desk note #549255 by @Corcholog).


open scoped BigOperators Matrix

namespace BrouwerFull

section SpectralHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthonormal eigenvectors of a real Hermitian matrix ordered to match `eigenvalues₀`. -/
noncomputable def eigVec₀ {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (j : Fin (Fintype.card ι)) : ι → ℝ :=
  (hA.eigenvectorBasis ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))) j)).ofLp

lemma mulVec_eigVec₀ {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (j : Fin (Fintype.card ι)) :
    A.mulVec (eigVec₀ hA j) = hA.eigenvalues₀ j • eigVec₀ hA j := by
  simpa [eigVec₀, Matrix.IsHermitian.eigenvalues] using
    hA.mulVec_eigenvectorBasis ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))) j)

lemma dotProduct_eigVec₀ {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (j k : Fin (Fintype.card ι)) :
    dotProduct (eigVec₀ hA j) (eigVec₀ hA k) = if j = k then 1 else 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have horth := hA.eigenvectorBasis.orthonormal
  have h1 : inner ℝ (hA.eigenvectorBasis (e j)) (hA.eigenvectorBasis (e k)) =
      dotProduct (eigVec₀ hA j) (eigVec₀ hA k) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [eigVec₀, e, dotProduct, mul_comm]
  rw [← h1]
  by_cases hjk : j = k
  · subst hjk
    simp [horth.1 (e j)]
  · have hne : e j ≠ e k := fun h => hjk (e.injective h)
    simp [hjk, horth.2 hne]

lemma parseval_eigVec₀ {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : ι → ℝ) :
    dotProduct v v = ∑ j : Fin (Fintype.card ι), (dotProduct v (eigVec₀ hA j)) ^ 2 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let b := hA.eigenvectorBasis
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hnorm : ‖x‖ ^ 2 = ∑ i : ι, ‖inner ℝ (b i) x‖ ^ 2 := by
    have := b.sum_sq_norm_inner_right x
    linarith
  have hx : ‖x‖ ^ 2 = dotProduct v v := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, dotProduct, sq]
  have hinner : ∀ i : ι, ‖inner ℝ (b i) x‖ ^ 2 = (dotProduct v (b i).ofLp) ^ 2 := by
    intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, sq_abs]
    simp [x, dotProduct]
  rw [← hx, hnorm]
  simp_rw [hinner]
  exact (Fintype.sum_equiv e (fun j => (dotProduct v (eigVec₀ hA j)) ^ 2)
    (fun i => (dotProduct v (b i).ofLp) ^ 2) (fun j => rfl)).symm

lemma quad_eq_sum_eigenvalues₀ {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : ι → ℝ) :
    dotProduct v (A.mulVec v) =
      ∑ j : Fin (Fintype.card ι), hA.eigenvalues₀ j * (dotProduct v (eigVec₀ hA j)) ^ 2 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let b := hA.eigenvectorBasis
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hx : x = ∑ i : ι, inner ℝ (b i) x • b i := (b.sum_repr' x).symm
  have hinner : ∀ i : ι, inner ℝ (b i) x = dotProduct v (b i).ofLp := by
    intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [x, dotProduct]
  have hv : v = ∑ i : ι, dotProduct v (b i).ofLp • (b i).ofLp := by
    ext u
    have := congrArg (fun (y : EuclideanSpace ℝ ι) => y u) hx
    simpa [x, hinner] using this
  have hAv : A.mulVec v =
      ∑ i : ι, (dotProduct v (b i).ofLp * hA.eigenvalues i) • (b i).ofLp := by
    conv_lhs => rw [hv]
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
  rw [hAv, dotProduct_sum]
  have hsum : ∑ i : ι, dotProduct v ((dotProduct v (b i).ofLp * hA.eigenvalues i) • (b i).ofLp) =
      ∑ i : ι, hA.eigenvalues i * (dotProduct v (b i).ofLp) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [dotProduct_smul, smul_eq_mul]
    ring
  rw [hsum]
  exact (Fintype.sum_equiv e (fun j => hA.eigenvalues₀ j * (dotProduct v (eigVec₀ hA j)) ^ 2)
    (fun i => hA.eigenvalues i * (dotProduct v (b i).ofLp) ^ 2) (fun j => by
      simp [eigVec₀, b, Matrix.IsHermitian.eigenvalues, e])).symm

omit [DecidableEq ι] in
lemma dotProduct_self_pos {v : ι → ℝ} (hv : v ≠ 0) : 0 < dotProduct v v := by
  have hnn : ∀ i, 0 ≤ v i * v i := fun i => mul_self_nonneg (v i)
  have hex : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => hnn j) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

omit [DecidableEq ι] in
/-- Dimension counting: if `S` has `finrank > k`, there exists a nonzero vector in `S`
    orthogonal to `k` given vectors. -/
lemma exists_ne_zero_in_submodule_orth {k : ℕ} (S : Submodule ℝ (ι → ℝ))
    (f : Fin k → (ι → ℝ)) (hdim : k < Module.finrank ℝ S) :
    ∃ v ∈ S, v ≠ 0 ∧ ∀ a : Fin k, dotProduct v (f a) = 0 := by
  let L : S →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun v a => dotProduct v.1 (f a)
      map_add' := fun u v => by ext a; simp [add_dotProduct]
      map_smul' := fun c v => by ext a; simp [smul_dotProduct] }
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hrng : Module.finrank ℝ (LinearMap.range L) ≤ k := by
    calc Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin k → ℝ) :=
          Submodule.finrank_le _
      _ = k := Module.finrank_fin_fun ℝ
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  have hnt : Nontrivial (LinearMap.ker L) := Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨⟨v, hvS⟩, hvker⟩, hne⟩ := exists_ne (0 : LinearMap.ker L)
  refine ⟨v, hvS, ?_, ?_⟩
  · intro hv0
    exact hne (Subtype.ext (Subtype.ext hv0))
  · intro a
    have := congrFun hvker a
    simpa [L] using this

/-- Courant–Fischer lower bound: a `(k+1)`-dimensional subspace on which `vᵀ A v ≥ c ‖v‖²`
    forces `λ_k(A) ≥ c`. -/
lemma courant_fischer_ge {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) (c : ℝ) (S : Submodule ℝ (ι → ℝ))
    (hdim : k.val < Module.finrank ℝ S)
    (hquad : ∀ v ∈ S, c * dotProduct v v ≤ dotProduct v (A.mulVec v)) :
    c ≤ hA.eigenvalues₀ k := by
  let f : Fin k.val → (ι → ℝ) := fun a => eigVec₀ hA ⟨a.val, by omega⟩
  obtain ⟨v, hvS, hv0, horth⟩ := exists_ne_zero_in_submodule_orth S f hdim
  have hpos : 0 < dotProduct v v := dotProduct_self_pos hv0
  have h1 := hquad v hvS
  rw [quad_eq_sum_eigenvalues₀ hA v] at h1
  have h2 : ∑ j : Fin (Fintype.card ι), hA.eigenvalues₀ j * (dotProduct v (eigVec₀ hA j)) ^ 2 ≤
      hA.eigenvalues₀ k * dotProduct v v := by
    rw [parseval_eigVec₀ hA v, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hjk : j.val < k.val
    · have h0 : dotProduct v (eigVec₀ hA j) = 0 := by
        simpa [f] using horth ⟨j.val, hjk⟩
      simp [h0]
    · have hle : hA.eigenvalues₀ j ≤ hA.eigenvalues₀ k :=
        hA.eigenvalues₀_antitone (by exact Nat.le_of_not_lt hjk)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  nlinarith

/-- Strict Courant–Fischer lower bound. -/
lemma courant_fischer_gt {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) (c : ℝ) (S : Submodule ℝ (ι → ℝ))
    (hdim : k.val < Module.finrank ℝ S)
    (hquad : ∀ v ∈ S, v ≠ 0 → c * dotProduct v v < dotProduct v (A.mulVec v)) :
    c < hA.eigenvalues₀ k := by
  let f : Fin k.val → (ι → ℝ) := fun a => eigVec₀ hA ⟨a.val, by omega⟩
  obtain ⟨v, hvS, hv0, horth⟩ := exists_ne_zero_in_submodule_orth S f hdim
  have hpos : 0 < dotProduct v v := dotProduct_self_pos hv0
  have h1 := hquad v hvS hv0
  rw [quad_eq_sum_eigenvalues₀ hA v] at h1
  have h2 : ∑ j : Fin (Fintype.card ι), hA.eigenvalues₀ j * (dotProduct v (eigVec₀ hA j)) ^ 2 ≤
      hA.eigenvalues₀ k * dotProduct v v := by
    rw [parseval_eigVec₀ hA v, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hjk : j.val < k.val
    · have h0 : dotProduct v (eigVec₀ hA j) = 0 := by
        simpa [f] using horth ⟨j.val, hjk⟩
      simp [h0]
    · have hle : hA.eigenvalues₀ j ≤ hA.eigenvalues₀ k :=
        hA.eigenvalues₀_antitone (by exact Nat.le_of_not_lt hjk)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  nlinarith

/-- Courant–Fischer upper bound: a subspace of dimension `|ι| - k` on which `vᵀ A v ≤ c ‖v‖²`
    forces `λ_k(A) ≤ c`. -/
lemma courant_fischer_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) (c : ℝ) (S : Submodule ℝ (ι → ℝ))
    (hdim : Fintype.card ι - 1 - k.val < Module.finrank ℝ S)
    (hquad : ∀ v ∈ S, dotProduct v (A.mulVec v) ≤ c * dotProduct v v) :
    hA.eigenvalues₀ k ≤ c := by
  let m := Fintype.card ι - 1 - k.val
  let f : Fin m → (ι → ℝ) := fun a => eigVec₀ hA ⟨k.val + 1 + a.val, by omega⟩
  obtain ⟨v, hvS, hv0, horth⟩ := exists_ne_zero_in_submodule_orth S f hdim
  have hpos : 0 < dotProduct v v := dotProduct_self_pos hv0
  have h1 := hquad v hvS
  rw [quad_eq_sum_eigenvalues₀ hA v] at h1
  have h2 : hA.eigenvalues₀ k * dotProduct v v ≤
      ∑ j : Fin (Fintype.card ι), hA.eigenvalues₀ j * (dotProduct v (eigVec₀ hA j)) ^ 2 := by
    rw [parseval_eigVec₀ hA v, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hjk : k.val < j.val
    · have h0 : dotProduct v (eigVec₀ hA j) = 0 := by
        have := horth ⟨j.val - (k.val + 1), by omega⟩
        have hidx : (⟨k.val + 1 + (j.val - (k.val + 1)), by omega⟩ : Fin (Fintype.card ι)) = j := by
          ext; dsimp; omega
        simpa [f, hidx] using this
      simp [h0]
    · have hle : hA.eigenvalues₀ k ≤ hA.eigenvalues₀ j :=
        hA.eigenvalues₀_antitone (by exact Nat.le_of_not_lt hjk)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  nlinarith

omit [DecidableEq ι] in
/-- Span of an orthonormal family of `m` vectors has `finrank = m`. -/
lemma finrank_span_orthonormal {m : ℕ} (u : Fin m → (ι → ℝ))
    (horth : ∀ a b : Fin m, dotProduct (u a) (u b) = if a = b then 1 else 0) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = m := by
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have hdot : dotProduct (∑ b : Fin m, g b • u b) (u a) = 0 := by rw [hg, zero_dotProduct]
    rw [sum_dotProduct] at hdot
    have : ∑ b : Fin m, dotProduct (g b • u b) (u a) = g a := by
      simp_rw [smul_dotProduct, smul_eq_mul, horth, mul_ite, mul_one, mul_zero]
      simp
    linarith
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- Weyl's eigenvalue perturbation bound from quadratic-form operator norm. -/
lemma weyl_abs_sub_le {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (C : ℝ) (hC : ∀ v : ι → ℝ, |dotProduct v ((A - B).mulVec v)| ≤ C * dotProduct v v)
    (k : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ C := by
  have hone : ∀ {X Y : Matrix ι ι ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian),
      (∀ v : ι → ℝ, dotProduct v (X.mulVec v) - C * dotProduct v v ≤ dotProduct v (Y.mulVec v)) →
      hX.eigenvalues₀ k - C ≤ hY.eigenvalues₀ k := by
    intro X Y hX hY hXY
    let u : Fin (k.val + 1) → (ι → ℝ) := fun a => eigVec₀ hX ⟨a.val, by omega⟩
    have horth : ∀ a b : Fin (k.val + 1), dotProduct (u a) (u b) = if a = b then 1 else 0 := by
      intro a b
      have := dotProduct_eigVec₀ hX ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
      by_cases hab : a = b
      · subst hab; simpa [u] using this
      · have hne : (⟨a.val, by omega⟩ : Fin (Fintype.card ι)) ≠ ⟨b.val, by omega⟩ :=
          fun h => hab (Fin.ext (Fin.mk.inj h))
        simpa [u, hab, hne] using this
    apply courant_fischer_ge hY k (hX.eigenvalues₀ k - C) (Submodule.span ℝ (Set.range u))
    · rw [finrank_span_orthonormal u horth]; omega
    · intro v hv
      have hXge : hX.eigenvalues₀ k * dotProduct v v ≤ dotProduct v (X.mulVec v) := by
        rw [Submodule.mem_span_range_iff_exists_fun] at hv
        obtain ⟨c, rfl⟩ := hv
        rw [quad_eq_sum_eigenvalues₀ hX, parseval_eigVec₀ hX, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        by_cases hjk : j.val ≤ k.val
        · exact mul_le_mul_of_nonneg_right (hX.eigenvalues₀_antitone hjk) (sq_nonneg _)
        · have h0 : dotProduct (∑ a : Fin (k.val + 1), c a • u a) (eigVec₀ hX j) = 0 := by
            rw [sum_dotProduct]
            apply Finset.sum_eq_zero
            intro a _
            rw [smul_dotProduct, smul_eq_mul]
            have hne : (⟨a.val, by omega⟩ : Fin (Fintype.card ι)) ≠ j := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [dotProduct_eigVec₀ hX _ j, if_neg hne, mul_zero]
          simp [h0]
      have := hXY v
      linarith
  rw [abs_le]
  constructor
  · have := hone hB hA (fun v => by
      have h := (abs_le.mp (hC v)).1
      rw [Matrix.sub_mulVec, dotProduct_sub] at h
      linarith)
    linarith
  · have := hone hA hB (fun v => by
      have h := (abs_le.mp (hC v)).2
      rw [Matrix.sub_mulVec, dotProduct_sub] at h
      linarith)
    linarith

/-- If an orthonormal family of `|ι|` eigenvectors of `A` has decreasing eigenvalues `d`,
    then `hA.eigenvalues₀ = d`. -/
lemma eigenvalues₀_eq_of_antitone_orthonormal {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u : Fin (Fintype.card ι) → (ι → ℝ)) (d : Fin (Fintype.card ι) → ℝ)
    (horth : ∀ a b, dotProduct (u a) (u b) = if a = b then 1 else 0)
    (heig : ∀ a, A.mulVec (u a) = d a • u a)
    (hanti : Antitone d) :
    ∀ k : Fin (Fintype.card ι), hA.eigenvalues₀ k = d k := by
  intro k
  apply le_antisymm
  · let m := Fintype.card ι - k.val
    let w : Fin m → (ι → ℝ) := fun a => u ⟨k.val + a.val, by omega⟩
    have hworth : ∀ a b : Fin m, dotProduct (w a) (w b) = if a = b then 1 else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab
        simpa [w] using horth ⟨k.val + a.val, by omega⟩ ⟨k.val + a.val, by omega⟩
      · have hne : (⟨k.val + a.val, by omega⟩ : Fin (Fintype.card ι)) ≠ ⟨k.val + b.val, by omega⟩ := by
          intro h; apply hab; ext; have := congrArg Fin.val h; dsimp at this; omega
        simpa [w, hab, hne] using horth ⟨k.val + a.val, by omega⟩ ⟨k.val + b.val, by omega⟩
    apply courant_fischer_le hA k (d k) (Submodule.span ℝ (Set.range w))
    · rw [finrank_span_orthonormal w hworth]; omega
    · intro v hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      have hAv : A.mulVec (∑ a : Fin m, c a • w a) =
          ∑ a : Fin m, (c a * d ⟨k.val + a.val, by omega⟩) • w a := by
        rw [Matrix.mulVec_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [Matrix.mulVec_smul, show A.mulVec (w a) = d ⟨k.val + a.val, by omega⟩ • w a from heig _,
          smul_smul, mul_comm]
      have hquad : dotProduct (∑ a : Fin m, c a • w a) (A.mulVec (∑ a : Fin m, c a • w a)) =
          ∑ a : Fin m, d ⟨k.val + a.val, by omega⟩ * c a ^ 2 := by
        rw [hAv, sum_dotProduct]
        apply Finset.sum_congr rfl; intro a _
        rw [dotProduct_sum]
        have : ∑ b : Fin m, dotProduct (c a • w a) ((c b * d ⟨k.val + b.val, by omega⟩) • w b) =
            c a * (c a * d ⟨k.val + a.val, by omega⟩) := by
          simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, hworth, mul_ite, mul_one, mul_zero]
          simp
        rw [this]; ring
      have hnorm : dotProduct (∑ a : Fin m, c a • w a) (∑ a : Fin m, c a • w a) =
          ∑ a : Fin m, c a ^ 2 := by
        rw [sum_dotProduct]
        apply Finset.sum_congr rfl; intro a _
        rw [dotProduct_sum]
        simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, hworth, mul_ite, mul_one, mul_zero]
        simp [sq]
      rw [hquad, hnorm, Finset.mul_sum]
      apply Finset.sum_le_sum; intro a _
      exact mul_le_mul_of_nonneg_right (hanti (show k ≤ ⟨k.val + a.val, by omega⟩ by exact Nat.le_add_right _ _)) (sq_nonneg _)
  · let m := k.val + 1
    let w : Fin m → (ι → ℝ) := fun a => u ⟨a.val, by omega⟩
    have hworth : ∀ a b : Fin m, dotProduct (w a) (w b) = if a = b then 1 else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab
        simpa [w] using horth ⟨a.val, by omega⟩ ⟨a.val, by omega⟩
      · have hne : (⟨a.val, by omega⟩ : Fin (Fintype.card ι)) ≠ ⟨b.val, by omega⟩ := by
          intro h; apply hab; ext; exact Fin.mk.inj h
        simpa [w, hab, hne] using horth ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
    apply courant_fischer_ge hA k (d k) (Submodule.span ℝ (Set.range w))
    · rw [finrank_span_orthonormal w hworth]; omega
    · intro v hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      have hAv : A.mulVec (∑ a : Fin m, c a • w a) =
          ∑ a : Fin m, (c a * d ⟨a.val, by omega⟩) • w a := by
        rw [Matrix.mulVec_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [Matrix.mulVec_smul, show A.mulVec (w a) = d ⟨a.val, by omega⟩ • w a from heig _,
          smul_smul, mul_comm]
      have hquad : dotProduct (∑ a : Fin m, c a • w a) (A.mulVec (∑ a : Fin m, c a • w a)) =
          ∑ a : Fin m, d ⟨a.val, by omega⟩ * c a ^ 2 := by
        rw [hAv, sum_dotProduct]
        apply Finset.sum_congr rfl; intro a _
        rw [dotProduct_sum]
        have : ∑ b : Fin m, dotProduct (c a • w a) ((c b * d ⟨b.val, by omega⟩) • w b) =
            c a * (c a * d ⟨a.val, by omega⟩) := by
          simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, hworth, mul_ite, mul_one, mul_zero]
          simp
        rw [this]; ring
      have hnorm : dotProduct (∑ a : Fin m, c a • w a) (∑ a : Fin m, c a • w a) =
          ∑ a : Fin m, c a ^ 2 := by
        rw [sum_dotProduct]
        apply Finset.sum_congr rfl; intro a _
        rw [dotProduct_sum]
        simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, hworth, mul_ite, mul_one, mul_zero]
        simp [sq]
      rw [hquad, hnorm, Finset.mul_sum]
      apply Finset.sum_le_sum; intro a _
      exact mul_le_mul_of_nonneg_right (hanti (show (⟨a.val, by omega⟩ : Fin (Fintype.card ι)) ≤ k by exact Nat.le_of_lt_succ a.isLt)) (sq_nonneg _)

/-- Reindexing a Hermitian matrix by an equivalence preserves `eigenvalues₀`. -/
lemma eigenvalues₀_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (e : ι ≃ κ)
    (hB : (Matrix.reindex e e A).IsHermitian) (k : Fin (Fintype.card ι)) :
    hB.eigenvalues₀ (Fin.cast (Fintype.card_congr e) k) = hA.eigenvalues₀ k := by
  let u : Fin (Fintype.card κ) → (κ → ℝ) := fun j x =>
    eigVec₀ hA (Fin.cast (Fintype.card_congr e.symm) j) (e.symm x)
  let d : Fin (Fintype.card κ) → ℝ := fun j =>
    hA.eigenvalues₀ (Fin.cast (Fintype.card_congr e.symm) j)
  have horth : ∀ a b, dotProduct (u a) (u b) = if a = b then 1 else 0 := by
    intro a b
    have hdot : dotProduct (u a) (u b) =
        dotProduct (eigVec₀ hA (Fin.cast (Fintype.card_congr e.symm) a))
          (eigVec₀ hA (Fin.cast (Fintype.card_congr e.symm) b)) := by
      simp only [dotProduct, u]
      exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl))
    rw [hdot, dotProduct_eigVec₀]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : Fin.cast (Fintype.card_congr e.symm) a ≠ Fin.cast (Fintype.card_congr e.symm) b :=
        fun h => hab (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hab, hne]
  have heig : ∀ a, (Matrix.reindex e e A).mulVec (u a) = d a • u a := by
    intro a
    ext x
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, u, d,
      Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_equiv e.symm
      (fun y => A (e.symm x) (e.symm y) * eigVec₀ hA (Fin.cast (Fintype.card_congr e.symm) a) (e.symm y))
      (fun z => A (e.symm x) z * eigVec₀ hA (Fin.cast (Fintype.card_congr e.symm) a) z)
      (fun _ => rfl)]
    have := congrFun (mulVec_eigVec₀ hA (Fin.cast (Fintype.card_congr e.symm) a)) (e.symm x)
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this
  have hanti : Antitone d := fun a b hab =>
    hA.eigenvalues₀_antitone (show (Fin.cast (Fintype.card_congr e.symm) a : Fin (Fintype.card ι)) ≤ _ from hab)
  have hres := eigenvalues₀_eq_of_antitone_orthonormal hB u d horth heig hanti
    (Fin.cast (Fintype.card_congr e) k)
  simpa [d] using hres

omit [DecidableEq ι] in
/-- Bessel's inequality for an orthonormal family in `ι → ℝ`. -/
lemma bessel_orthonormal {k : ℕ} (u : Fin k → (ι → ℝ))
    (horth : ∀ a b, dotProduct (u a) (u b) = if a = b then 1 else 0)
    (v : ι → ℝ) :
    ∑ a : Fin k, (dotProduct v (u a)) ^ 2 ≤ dotProduct v v := by
  let w : ι → ℝ := v - ∑ a : Fin k, dotProduct v (u a) • u a
  have hnn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have h1 : dotProduct w w = dotProduct v v - ∑ a : Fin k, (dotProduct v (u a)) ^ 2 := by
    have hvu : dotProduct v (∑ a : Fin k, dotProduct v (u a) • u a) =
        ∑ a : Fin k, (dotProduct v (u a)) ^ 2 := by
      rw [dotProduct_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [dotProduct_smul, smul_eq_mul, sq]
    have huv : dotProduct (∑ a : Fin k, dotProduct v (u a) • u a) v =
        ∑ a : Fin k, (dotProduct v (u a)) ^ 2 := by
      rw [dotProduct_comm, hvu]
    have huu : dotProduct (∑ a : Fin k, dotProduct v (u a) • u a)
        (∑ b : Fin k, dotProduct v (u b) • u b) = ∑ a : Fin k, (dotProduct v (u a)) ^ 2 := by
      rw [sum_dotProduct]
      apply Finset.sum_congr rfl; intro a _
      rw [dotProduct_sum]
      simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, horth, mul_ite, mul_one, mul_zero]
      simp [sq]
    simp only [w, sub_dotProduct, dotProduct_sub, hvu, huv, huu]
    ring
  linarith

/-- For any orthonormal family `u_0, ..., u_{k-1}` and any real Hermitian matrix `A` and scalar `r`,
    `∑ a, u_aᵀ A u_a ≤ k * r + ∑ j, max (λ_j(A) - r) 0`. -/
lemma sum_quad_le_sum_pos_eig {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {k : ℕ} (u : Fin k → (ι → ℝ))
    (horth : ∀ a b, dotProduct (u a) (u b) = if a = b then 1 else 0)
    (r : ℝ) :
    ∑ a : Fin k, dotProduct (u a) (A.mulVec (u a)) ≤
      (k : ℝ) * r + ∑ j : Fin (Fintype.card ι), max (hA.eigenvalues₀ j - r) 0 := by
  have h1 : ∀ a : Fin k, dotProduct (u a) (A.mulVec (u a)) - r ≤
      ∑ j : Fin (Fintype.card ι), max (hA.eigenvalues₀ j - r) 0 * (dotProduct (u a) (eigVec₀ hA j)) ^ 2 := by
    intro a
    have hnorm : ∑ j : Fin (Fintype.card ι), (dotProduct (u a) (eigVec₀ hA j)) ^ 2 = 1 := by
      rw [← parseval_eigVec₀ hA (u a), horth a a, if_pos rfl]
    rw [quad_eq_sum_eigenvalues₀ hA (u a)]
    have hsub : (∑ j : Fin (Fintype.card ι), hA.eigenvalues₀ j * (dotProduct (u a) (eigVec₀ hA j)) ^ 2) - r =
        ∑ j : Fin (Fintype.card ι), (hA.eigenvalues₀ j - r) * (dotProduct (u a) (eigVec₀ hA j)) ^ 2 := by
      have hr : r = ∑ j : Fin (Fintype.card ι), r * (dotProduct (u a) (eigVec₀ hA j)) ^ 2 := by
        rw [← Finset.mul_sum, hnorm, mul_one]
      conv_lhs => rw [hr]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsub]
    apply Finset.sum_le_sum; intro j _
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hsum : (∑ a : Fin k, dotProduct (u a) (A.mulVec (u a))) - (k : ℝ) * r ≤
      ∑ j : Fin (Fintype.card ι), max (hA.eigenvalues₀ j - r) 0 *
        ∑ a : Fin k, (dotProduct (u a) (eigVec₀ hA j)) ^ 2 := by
    calc (∑ a : Fin k, dotProduct (u a) (A.mulVec (u a))) - (k : ℝ) * r
        = ∑ a : Fin k, (dotProduct (u a) (A.mulVec (u a)) - r) := by
          simp [Finset.sum_sub_distrib]
      _ ≤ ∑ a : Fin k, ∑ j : Fin (Fintype.card ι),
            max (hA.eigenvalues₀ j - r) 0 * (dotProduct (u a) (eigVec₀ hA j)) ^ 2 :=
          Finset.sum_le_sum fun a _ => h1 a
      _ = ∑ j : Fin (Fintype.card ι), ∑ a : Fin k,
            max (hA.eigenvalues₀ j - r) 0 * (dotProduct (u a) (eigVec₀ hA j)) ^ 2 :=
          Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro j _
          rw [← Finset.mul_sum]
  have hbound : ∑ j : Fin (Fintype.card ι), max (hA.eigenvalues₀ j - r) 0 *
      ∑ a : Fin k, (dotProduct (u a) (eigVec₀ hA j)) ^ 2 ≤
      ∑ j : Fin (Fintype.card ι), max (hA.eigenvalues₀ j - r) 0 := by
    apply Finset.sum_le_sum; intro j _
    have hbes : ∑ a : Fin k, (dotProduct (u a) (eigVec₀ hA j)) ^ 2 ≤ 1 := by
      have hcomm : ∀ a, dotProduct (u a) (eigVec₀ hA j) = dotProduct (eigVec₀ hA j) (u a) :=
        fun a => dotProduct_comm _ _
      simp_rw [hcomm]
      calc ∑ a : Fin k, (dotProduct (eigVec₀ hA j) (u a)) ^ 2
          ≤ dotProduct (eigVec₀ hA j) (eigVec₀ hA j) := bessel_orthonormal u horth (eigVec₀ hA j)
        _ = 1 := by rw [dotProduct_eigVec₀, if_pos rfl]
    calc max (hA.eigenvalues₀ j - r) 0 * ∑ a : Fin k, (dotProduct (u a) (eigVec₀ hA j)) ^ 2
        ≤ max (hA.eigenvalues₀ j - r) 0 * 1 :=
          mul_le_mul_of_nonneg_left hbes (le_max_right _ _)
      _ = max (hA.eigenvalues₀ j - r) 0 := mul_one _
  linarith

/-- Complement Laplacian spectrum identity: for PSD symmetric `L, Lc` with `L *ᵥ 1 = 0`,
    `L + Lc + J = n • I`, we have `λ_a(Lc) = n - λ_{n-2-a}(L)` for `a < n - 1` and
    `λ_{n-1}(L) = λ_{n-1}(Lc) = 0`. -/
lemma eigenvalues₀_complement_lap {L Lc : Matrix ι ι ℝ}
    (hL : L.IsHermitian) (hLc : Lc.IsHermitian)
    (hL_psd : ∀ v : ι → ℝ, 0 ≤ dotProduct v (L.mulVec v))
    (hLc_psd : ∀ v : ι → ℝ, 0 ≤ dotProduct v (Lc.mulVec v))
    (hL_one : L.mulVec (fun _ => (1 : ℝ)) = 0)
    (hsum : L + Lc + Matrix.of (fun _ _ => (1 : ℝ)) = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ))
    (hn : 2 ≤ Fintype.card ι) :
    hL.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩ = 0 ∧
    (∀ a : Fin (Fintype.card ι), a.val < Fintype.card ι - 1 →
      hLc.eigenvalues₀ a = (Fintype.card ι : ℝ) -
        hL.eigenvalues₀ ⟨Fintype.card ι - 2 - a.val, by omega⟩) := by
  let n := Fintype.card ι
  let J : Matrix ι ι ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let B : Matrix ι ι ℝ := L - J
  have hJ_herm : J.IsHermitian := by
    ext x y; simp [J]
  have hB : B.IsHermitian := hL.sub hJ_herm
  have hJ_mulVec : ∀ v : ι → ℝ, J.mulVec v = (fun _ => ∑ x : ι, v x) := by
    intro v; ext y; simp [J, Matrix.mulVec, dotProduct]
  have hB_one : B.mulVec (fun _ => (1 : ℝ)) = (-(n : ℝ)) • (fun _ => (1 : ℝ)) := by
    ext x
    simp [B, Matrix.sub_mulVec, hL_one, hJ_mulVec, n]
  have hB_last : hB.eigenvalues₀ ⟨n - 1, by omega⟩ = -(n : ℝ) := by
    apply le_antisymm
    · -- ≤ -n by testing on 1
      let S : Submodule ℝ (ι → ℝ) := Submodule.span ℝ {(fun _ : ι => (1 : ℝ))}
      have h1ne : (fun _ : ι => (1 : ℝ)) ≠ 0 := by
        intro h
        have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨x⟩ := hne
        have := congrFun h x
        norm_num at this
      have hdim : Module.finrank ℝ S = 1 := finrank_span_singleton h1ne
      apply courant_fischer_le hB ⟨n - 1, by omega⟩ (-(n : ℝ)) S (by dsimp [n]; rw [hdim]; omega)
      intro v hv
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [Matrix.mulVec_smul, hB_one, smul_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hdot1 : dotProduct (fun _ : ι => (1 : ℝ)) (fun _ : ι => (1 : ℝ)) = (n : ℝ) := by
        simp [dotProduct, n]
      rw [hdot1]; ring_nf; exact le_rfl
    · -- ≥ -n because for every v, vᵀ B v = vᵀ L v - (∑ v)^2 ≥ -n ‖v‖^2
      have hB_ge : ∀ v : ι → ℝ, -(n : ℝ) * dotProduct v v ≤ dotProduct v (B.mulVec v) := by
        intro v
        have hL0 := hL_psd v
        have hcs : (∑ x : ι, v x) ^ 2 ≤ (n : ℝ) * dotProduct v v := by
          have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := v)
          simpa [dotProduct, sq, n] using this
        have hJv : dotProduct v (J.mulVec v) = (∑ x : ι, v x) ^ 2 := by
          rw [hJ_mulVec]; simp [dotProduct, ← Finset.sum_mul, sq]
        rw [show dotProduct v (B.mulVec v) = dotProduct v (L.mulVec v) - dotProduct v (J.mulVec v) by
          simp [B, Matrix.sub_mulVec, dotProduct_sub], hJv]
        linarith
      have hv := hB_ge (eigVec₀ hB ⟨n - 1, by omega⟩)
      rw [mulVec_eigVec₀, dotProduct_smul, smul_eq_mul, dotProduct_eigVec₀, if_pos rfl] at hv
      linarith
  -- Every eigenvector eigVec₀ hB a with a < n - 1 has eigenvalue ≥ 0, hence is orthogonal to 1
  have hB_ge0 : ∀ a : Fin n, a.val < n - 1 → 0 ≤ hB.eigenvalues₀ a := by
    intro a ha
    -- Subspace {v | ∑ v = 0} has dimension n - 1 and on it vᵀ B v = vᵀ L v ≥ 0
    let f : Fin 1 → (ι → ℝ) := fun _ _ => (1 : ℝ)
    let Lmap : (ι → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun v _ => ∑ x : ι, v x
        map_add' := fun u v => by ext _; simp [Finset.sum_add_distrib]
        map_smul' := fun c v => by ext _; simp [← Finset.mul_sum] }
    have hdim : n - 1 ≤ Module.finrank ℝ (LinearMap.ker Lmap) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Lmap
      have hdom : Module.finrank ℝ (ι → ℝ) = n := by simp [n]
      have hrng : Module.finrank ℝ (LinearMap.range Lmap) ≤ 1 := by
        calc Module.finrank ℝ (LinearMap.range Lmap) ≤ Module.finrank ℝ (Fin 1 → ℝ) :=
              Submodule.finrank_le _
          _ = 1 := Module.finrank_fin_fun ℝ
      omega
    apply courant_fischer_ge hB a 0 (LinearMap.ker Lmap) (by omega)
    intro v hv
    have hsum0 : ∑ x : ι, v x = 0 := by
      have := congrFun hv 0; simpa [Lmap] using this
    have hJv : J.mulVec v = 0 := by ext x; simp [hJ_mulVec, hsum0]
    rw [show B.mulVec v = L.mulVec v by simp [B, Matrix.sub_mulVec, hJv]]
    simpa using hL_psd v
  have hB_orth1 : ∀ a : Fin n, a.val < n - 1 → ∑ x : ι, eigVec₀ hB a x = 0 := by
    intro a ha
    have h0 := hB_ge0 a ha
    have h1 : dotProduct (fun _ : ι => (1 : ℝ)) (B.mulVec (eigVec₀ hB a)) =
        hB.eigenvalues₀ a * ∑ x : ι, eigVec₀ hB a x := by
      rw [mulVec_eigVec₀, dotProduct_smul, smul_eq_mul]; simp [dotProduct]
    have h2 : dotProduct (fun _ : ι => (1 : ℝ)) (B.mulVec (eigVec₀ hB a)) =
        -(n : ℝ) * ∑ x : ι, eigVec₀ hB a x := by
      have hT : Bᵀ = B := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.eq
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, hB_one, smul_dotProduct,
        smul_eq_mul]
      simp [dotProduct]
    have hne : hB.eigenvalues₀ a + (n : ℝ) ≠ 0 := by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      linarith
    have hprod : (hB.eigenvalues₀ a + (n : ℝ)) * ∑ x : ι, eigVec₀ hB a x = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left hne
  -- Also eigVec₀ hB (n - 1) is a multiple of 1, or simply construct explicit unit vector u1 = (1/√n) • 1
  -- which is orthogonal to eigVec₀ hB a for all a < n - 1!
  let u1 : ι → ℝ := fun _ => (Real.sqrt (n : ℝ))⁻¹
  have hu1_norm : dotProduct u1 u1 = 1 := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    simp only [dotProduct, u1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hn0)]
    exact mul_inv_cancel₀ (ne_of_gt hn0)
  have hu1_orth : ∀ a : Fin n, a.val < n - 1 → dotProduct (eigVec₀ hB a) u1 = 0 := by
    intro a ha
    simp only [dotProduct, u1, ← Finset.sum_mul, hB_orth1 a ha, zero_mul]
  -- Simultaneous orthonormal basis for L: uL a = eigVec₀ hB a (a < n-1), uL (n-1) = u1
  let uL : Fin n → (ι → ℝ) := fun a => if h : a.val < n - 1 then eigVec₀ hB a else u1
  let dL : Fin n → ℝ := fun a => if h : a.val < n - 1 then hB.eigenvalues₀ a else 0
  have huL_orth : ∀ a b : Fin n, dotProduct (uL a) (uL b) = if a = b then 1 else 0 := by
    intro a b
    by_cases ha : a.val < n - 1 <;> by_cases hb : b.val < n - 1
    · simp only [uL, dif_pos ha, dif_pos hb, dotProduct_eigVec₀]
    · have hne : a ≠ b := fun h => hb (h ▸ ha)
      simp only [uL, dif_pos ha, dif_neg hb, hne, ↓reduceIte, hu1_orth a ha]
    · have hne : a ≠ b := fun h => ha (h.symm ▸ hb)
      simp only [uL, dif_neg ha, dif_pos hb, hne, ↓reduceIte]
      rw [dotProduct_comm]
      exact hu1_orth b hb
    · have heq : a = b := Fin.ext (by omega)
      subst heq
      simp only [uL, dif_neg ha, ↓reduceIte, hu1_norm]
  have huL_eig : ∀ a : Fin n, L.mulVec (uL a) = dL a • uL a := by
    intro a
    by_cases ha : a.val < n - 1
    · simp only [uL, dL, dif_pos ha]
      have hJ0 : J.mulVec (eigVec₀ hB a) = 0 := by ext x; simp [hJ_mulVec, hB_orth1 a ha]
      have hBe := mulVec_eigVec₀ hB a
      rw [show L.mulVec (eigVec₀ hB a) = B.mulVec (eigVec₀ hB a) by
        simp [B, Matrix.sub_mulVec, hJ0]]
      exact hBe
    · simp only [uL, dL, dif_neg ha, zero_smul]
      have hu1_eq : u1 = (Real.sqrt (n : ℝ))⁻¹ • (fun _ : ι => (1 : ℝ)) := by ext x; simp [u1]
      rw [hu1_eq, Matrix.mulVec_smul, hL_one, smul_zero]
  have hdL_anti : Antitone dL := by
    intro a b hab
    by_cases ha : a.val < n - 1 <;> by_cases hb : b.val < n - 1
    · simp only [dL, dif_pos ha, dif_pos hb]; exact hB.eigenvalues₀_antitone hab
    · simp only [dL, dif_pos ha, dif_neg hb]; exact hB_ge0 a ha
    · omega
    · simp only [dL, dif_neg ha, dif_neg hb]; exact le_rfl
  have hL_eigs : ∀ a : Fin n, hL.eigenvalues₀ a = dL a :=
    eigenvalues₀_eq_of_antitone_orthonormal hL uL dL huL_orth huL_eig hdL_anti
  -- Now same basis in reversed order for Lc!
  have hLc_eq : Lc = (n : ℝ) • (1 : Matrix ι ι ℝ) - J - L := by
    ext x y
    have := congrFun (congrFun hsum x) y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J, n]
    linarith
  let uLc : Fin n → (ι → ℝ) := fun a =>
    if h : a.val < n - 1 then eigVec₀ hB ⟨n - 2 - a.val, by omega⟩ else u1
  let dLc : Fin n → ℝ := fun a =>
    if h : a.val < n - 1 then (n : ℝ) - hB.eigenvalues₀ ⟨n - 2 - a.val, by omega⟩ else 0
  have huLc_orth : ∀ a b : Fin n, dotProduct (uLc a) (uLc b) = if a = b then 1 else 0 := by
    intro a b
    by_cases ha : a.val < n - 1 <;> by_cases hb : b.val < n - 1
    · simp only [uLc, dif_pos ha, dif_pos hb, dotProduct_eigVec₀]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (⟨n - 2 - a.val, by omega⟩ : Fin n) ≠ ⟨n - 2 - b.val, by omega⟩ := by
          intro h; apply hab; ext; have := congrArg Fin.val h; dsimp at this; omega
        simp [hab, hne]
    · have hne : a ≠ b := fun h => hb (h ▸ ha)
      simp only [uLc, dif_pos ha, dif_neg hb, hne, ↓reduceIte, hu1_orth ⟨n - 2 - a.val, by omega⟩ (by dsimp; omega)]
    · have hne : a ≠ b := fun h => ha (h.symm ▸ hb)
      simp only [uLc, dif_neg ha, dif_pos hb, hne, ↓reduceIte]
      rw [dotProduct_comm]
      exact hu1_orth ⟨n - 2 - b.val, by omega⟩ (by dsimp; omega)
    · have heq : a = b := Fin.ext (by omega)
      subst heq
      simp only [uLc, dif_neg ha, ↓reduceIte, hu1_norm]
  have huLc_eig : ∀ a : Fin n, Lc.mulVec (uLc a) = dLc a • uLc a := by
    intro a
    by_cases ha : a.val < n - 1
    · simp only [uLc, dLc, dif_pos ha]
      let a' : Fin n := ⟨n - 2 - a.val, by omega⟩
      have ha' : a'.val < n - 1 := by dsimp [a']; omega
      have hJ0 : J.mulVec (eigVec₀ hB a') = 0 := by ext x; simp [hJ_mulVec, hB_orth1 a' ha']
      have hLe := huL_eig a'
      simp only [uL, dL, dif_pos ha'] at hLe
      rw [hLc_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hJ0, sub_zero, hLe, sub_smul]
    · simp only [uLc, dLc, dif_neg ha, zero_smul]
      have hu1_eq : u1 = (Real.sqrt (n : ℝ))⁻¹ • (fun _ : ι => (1 : ℝ)) := by ext x; simp [u1]
      have hLc_one : Lc.mulVec (fun _ => (1 : ℝ)) = 0 := by
        rw [hLc_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          hL_one, sub_zero]
        ext x; simp [hJ_mulVec, n]
      rw [hu1_eq, Matrix.mulVec_smul, hLc_one, smul_zero]
  have hdLc_nonneg : ∀ a : Fin n, a.val < n - 1 → 0 ≤ (n : ℝ) - hB.eigenvalues₀ ⟨n - 2 - a.val, by omega⟩ := by
    intro a ha
    have hpsd := hLc_psd (uLc a)
    rw [huLc_eig a, dotProduct_smul, smul_eq_mul, huLc_orth a a, if_pos rfl, mul_one] at hpsd
    simp only [dLc, dif_pos ha] at hpsd
    exact hpsd
  have hdLc_anti : Antitone dLc := by
    intro a b hab
    by_cases ha : a.val < n - 1 <;> by_cases hb : b.val < n - 1
    · simp only [dLc, dif_pos ha, dif_pos hb]
      have hord : (⟨n - 2 - b.val, by omega⟩ : Fin n) ≤ ⟨n - 2 - a.val, by omega⟩ := by
        change n - 2 - b.val ≤ n - 2 - a.val; omega
      have := hB.eigenvalues₀_antitone hord
      linarith
    · simp only [dLc, dif_pos ha, dif_neg hb]
      exact hdLc_nonneg a ha
    · omega
    · simp only [dLc, dif_neg ha, dif_neg hb]; exact le_rfl
  have hLc_eigs : ∀ a : Fin n, hLc.eigenvalues₀ a = dLc a :=
    eigenvalues₀_eq_of_antitone_orthonormal hLc uLc dLc huLc_orth huLc_eig hdLc_anti
  constructor
  · have := hL_eigs ⟨n - 1, by omega⟩
    simpa [dL] using this
  · intro a ha
    have h1 := hLc_eigs a
    have h2 := hL_eigs ⟨n - 2 - a.val, by omega⟩
    have ha_n : a.val < n - 1 := ha
    have ha' : (⟨n - 2 - a.val, by omega⟩ : Fin n).val < n - 1 := by dsimp; omega
    simp only [dLc, dif_pos ha_n] at h1
    simp only [dL, dif_pos ha'] at h2
    linarith

end SpectralHelpers

section BaiHomotopy

/-- Laplacian matrix of a weighted split graph on `Fin r ⊕ Fin s` with clique `Fin r`,
    independent set `Fin s`, and cut weights `A : Fin r → Fin s → ℝ`. -/
def splitLap {r s : ℕ} (A : Fin r → Fin s → ℝ) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℝ :=
  Matrix.of fun x y => match x, y with
    | .inl i, .inl i' => if i = i' then ((r : ℝ) - 1) + ∑ j : Fin s, A i j else -1
    | .inl i, .inr j  => -A i j
    | .inr j, .inl i  => -A i j
    | .inr j, .inr j' => if j = j' then ∑ i : Fin r, A i j else 0

lemma splitLap_isHermitian {r s : ℕ} (A : Fin r → Fin s → ℝ) :
    (splitLap A).IsHermitian := by
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl i' =>
      by_cases h : i = i'
      · subst h; simp [splitLap]
      · simp [splitLap, h, Ne.symm h]
    | inr j => simp [splitLap]
  | inr j =>
    cases y with
    | inl i => simp [splitLap]
    | inr j' =>
      by_cases h : j = j'
      · subst h; simp [splitLap]
      · simp [splitLap, h, Ne.symm h]

lemma splitLap_mulVec_one {r s : ℕ} (A : Fin r → Fin s → ℝ) :
    (splitLap A).mulVec (fun _ => (1 : ℝ)) = 0 := by
  ext x
  cases x with
  | inl i =>
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_sum_type, splitLap,
      Matrix.of_apply, mul_one]
    have h1 : (∑ i' : Fin r, if i = i' then ((r : ℝ) - 1) + ∑ j : Fin s, A i j else -1) =
        ∑ j : Fin s, A i j := by
      have hpt : ∀ i' : Fin r, (if i = i' then ((r : ℝ) - 1) + ∑ j : Fin s, A i j else (-1 : ℝ)) =
          (if i' = i then (r : ℝ) + ∑ j : Fin s, A i j else 0) - 1 := by
        intro i'
        by_cases h : i = i'
        · subst h; simp; ring
        · simp [h, Ne.symm h]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h1, Finset.sum_neg_distrib]
    ring
  | inr j =>
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_sum_type, splitLap,
      Matrix.of_apply, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_neg_distrib]
    ring

lemma splitLap_quad {r s : ℕ} (A : Fin r → Fin s → ℝ) (v : Fin r ⊕ Fin s → ℝ) :
    dotProduct v ((splitLap A).mulVec v) =
      (∑ i : Fin r, ∑ i' : Fin r, (v (.inl i) - v (.inl i')) ^ 2) / 2 +
      ∑ i : Fin r, ∑ j : Fin s, A i j * (v (.inl i) - v (.inr j)) ^ 2 := by
  let u : Fin r → ℝ := fun i => v (.inl i)
  let w : Fin s → ℝ := fun j => v (.inr j)
  have hK : (∑ i : Fin r, ∑ i' : Fin r, (u i - u i') ^ 2) / 2 =
      (r : ℝ) * (∑ i : Fin r, u i ^ 2) - (∑ i : Fin r, u i) ^ 2 := by
    have hexp : ∀ i i' : Fin r, (u i - u i') ^ 2 = u i ^ 2 - 2 * u i * u i' + u i' ^ 2 :=
      fun _ _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have s1 : ∑ i : Fin r, ∑ _i' : Fin r, u i ^ 2 = (r : ℝ) * ∑ i : Fin r, u i ^ 2 := by
      simp [Finset.mul_sum]
    have s2 : ∑ i : Fin r, ∑ i' : Fin r, 2 * u i * u i' = 2 * (∑ i : Fin r, u i) ^ 2 := by
      have : ∀ i, ∑ i' : Fin r, 2 * u i * u i' = 2 * u i * ∑ i' : Fin r, u i' :=
        fun i => by rw [Finset.mul_sum]
      simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    have s3 : ∑ _i : Fin r, ∑ i' : Fin r, u i' ^ 2 = (r : ℝ) * ∑ i : Fin r, u i ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hcut : ∑ i : Fin r, ∑ j : Fin s, A i j * (u i - w j) ^ 2 =
      (∑ i : Fin r, (∑ j : Fin s, A i j) * u i ^ 2) +
      (∑ j : Fin s, (∑ i : Fin r, A i j) * w j ^ 2) -
      2 * (∑ i : Fin r, ∑ j : Fin s, A i j * u i * w j) := by
    have hexp : ∀ i j, A i j * (u i - w j) ^ 2 =
        A i j * u i ^ 2 + A i j * w j ^ 2 - 2 * (A i j * u i * w j) := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 1; congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_mul]
  -- Expand LHS directly
  have hlhs : dotProduct v ((splitLap A).mulVec v) =
      ((r : ℝ) * (∑ i : Fin r, u i ^ 2) - (∑ i : Fin r, u i) ^ 2) +
      (∑ i : Fin r, (∑ j : Fin s, A i j) * u i ^ 2) +
      (∑ j : Fin s, (∑ i : Fin r, A i j) * w j ^ 2) -
      2 * (∑ i : Fin r, ∑ j : Fin s, A i j * u i * w j) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, splitLap, Matrix.of_apply]
    have h1 : ∀ i : Fin r,
        (∑ i' : Fin r, (if i = i' then ((r : ℝ) - 1) + ∑ j : Fin s, A i j else -1) * u i') =
        ((r : ℝ) + ∑ j : Fin s, A i j) * u i - ∑ i' : Fin r, u i' := by
      intro i
      have hpt : ∀ i' : Fin r,
          (if i = i' then ((r : ℝ) - 1) + ∑ j : Fin s, A i j else -1) * u i' =
          (if i' = i then ((r : ℝ) + ∑ j : Fin s, A i j) * u i else 0) - u i' := by
        intro i'
        by_cases h : i = i'
        · subst h; simp; ring
        · simp [h, Ne.symm h]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp
    have h2 : ∀ j : Fin s,
        (∑ j' : Fin s, (if j = j' then ∑ i : Fin r, A i j else 0) * w j') =
        (∑ i : Fin r, A i j) * w j := by
      intro j
      simp [Finset.sum_ite_eq]
    change (∑ i : Fin r, u i *
        ((∑ i' : Fin r, (if i = i' then ((r : ℝ) - 1) + ∑ j : Fin s, A i j else -1) * u i') +
         ∑ j : Fin s, -A i j * w j)) +
      (∑ j : Fin s, w j *
        ((∑ i : Fin r, -A i j * u i) +
         ∑ j' : Fin s, (if j = j' then ∑ i : Fin r, A i j else 0) * w j')) = _
    simp_rw [h1, h2]
    have hp1 : ∑ i : Fin r, u i * (((r : ℝ) + ∑ j : Fin s, A i j) * u i - ∑ i' : Fin r, u i' +
        ∑ j : Fin s, -A i j * w j) =
        (r : ℝ) * (∑ i : Fin r, u i ^ 2) + (∑ i : Fin r, (∑ j : Fin s, A i j) * u i ^ 2) -
        (∑ i : Fin r, u i) ^ 2 - ∑ i : Fin r, ∑ j : Fin s, A i j * u i * w j := by
      have hpt : ∀ i : Fin r, u i * (((r : ℝ) + ∑ j : Fin s, A i j) * u i - ∑ i' : Fin r, u i' +
          ∑ j : Fin s, -A i j * w j) =
          (r : ℝ) * u i ^ 2 + (∑ j : Fin s, A i j) * u i ^ 2 - u i * (∑ i' : Fin r, u i') -
          ∑ j : Fin s, A i j * u i * w j := by
        intro i
        rw [mul_add, Finset.mul_sum]
        have : ∑ j : Fin s, u i * (-A i j * w j) = -(∑ j : Fin s, A i j * u i * w j) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [this]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hp2 : ∑ j : Fin s, w j * ((∑ i : Fin r, -A i j * u i) + (∑ i : Fin r, A i j) * w j) =
        (∑ j : Fin s, (∑ i : Fin r, A i j) * w j ^ 2) -
        ∑ i : Fin r, ∑ j : Fin s, A i j * u i * w j := by
      have hpt : ∀ j : Fin s, w j * ((∑ i : Fin r, -A i j * u i) + (∑ i : Fin r, A i j) * w j) =
          (∑ i : Fin r, A i j) * w j ^ 2 - ∑ i : Fin r, A i j * u i * w j := by
        intro j
        rw [mul_add, Finset.mul_sum]
        have : ∑ i : Fin r, w j * (-A i j * u i) = -(∑ i : Fin r, A i j * u i * w j) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [this]; ring
      simp_rw [hpt, Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_comm
    linarith
  change dotProduct v ((splitLap A).mulVec v) =
    (∑ i : Fin r, ∑ i' : Fin r, (u i - u i') ^ 2) / 2 +
    ∑ i : Fin r, ∑ j : Fin s, A i j * (u i - w j) ^ 2
  rw [hK, hcut, hlhs]
  ring

lemma splitLap_psd {r s : ℕ} (A : Fin r → Fin s → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (v : Fin r ⊕ Fin s → ℝ) :
    0 ≤ dotProduct v ((splitLap A).mulVec v) := by
  rw [splitLap_quad]
  apply add_nonneg
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hA i j) (sq_nonneg _)

lemma splitLap_one_quad {r s : ℕ} (v : Fin r ⊕ Fin s → ℝ)
    (hsum : ∑ i : Fin r, v (.inl i) + ∑ j : Fin s, v (.inr j) = 0) :
    dotProduct v ((splitLap (fun _ : Fin r => fun _ : Fin s => (1 : ℝ))).mulVec v) =
      (r : ℝ) * dotProduct v v + (s : ℝ) * (∑ i : Fin r, v (.inl i) ^ 2) +
      (∑ i : Fin r, v (.inl i)) ^ 2 := by
  rw [splitLap_quad]
  let u : Fin r → ℝ := fun i => v (.inl i)
  let w : Fin s → ℝ := fun j => v (.inr j)
  have hwsum : ∑ j : Fin s, w j = -(∑ i : Fin r, u i) := by
    change ∑ j : Fin s, v (.inr j) = -(∑ i : Fin r, v (.inl i))
    linarith
  have h1 : (∑ i : Fin r, ∑ i' : Fin r, (u i - u i') ^ 2) / 2 =
      (r : ℝ) * (∑ i : Fin r, u i ^ 2) - (∑ i : Fin r, u i) ^ 2 := by
    have hexp : ∀ i i', (u i - u i') ^ 2 = u i ^ 2 - 2 * u i * u i' + u i' ^ 2 := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have s1 : ∑ i : Fin r, ∑ _i' : Fin r, u i ^ 2 = (r : ℝ) * ∑ i : Fin r, u i ^ 2 := by
      simp [Finset.mul_sum]
    have s2 : ∑ i : Fin r, ∑ i' : Fin r, 2 * u i * u i' = 2 * (∑ i : Fin r, u i) ^ 2 := by
      have : ∀ i, ∑ i' : Fin r, 2 * u i * u i' = 2 * u i * ∑ i' : Fin r, u i' :=
        fun i => by rw [Finset.mul_sum]
      simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    have s3 : ∑ _i : Fin r, ∑ i' : Fin r, u i' ^ 2 = (r : ℝ) * ∑ i : Fin r, u i ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have h2 : ∑ i : Fin r, ∑ j : Fin s, (1 : ℝ) * (u i - w j) ^ 2 =
      (s : ℝ) * (∑ i : Fin r, u i ^ 2) + (r : ℝ) * (∑ j : Fin s, w j ^ 2) -
      2 * (∑ i : Fin r, u i) * (∑ j : Fin s, w j) := by
    have hexp : ∀ i j, (1 : ℝ) * (u i - w j) ^ 2 = u i ^ 2 + w j ^ 2 - 2 * u i * w j :=
      fun _ _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 : ∑ i : Fin r, ∑ _j : Fin s, u i ^ 2 = (s : ℝ) * ∑ i : Fin r, u i ^ 2 := by
      simp [Finset.mul_sum]
    have s2 : ∑ _i : Fin r, ∑ j : Fin s, w j ^ 2 = (r : ℝ) * ∑ j : Fin s, w j ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have s3 : ∑ i : Fin r, ∑ j : Fin s, 2 * u i * w j = 2 * (∑ i : Fin r, u i) * (∑ j : Fin s, w j) := by
      have : ∀ i, ∑ j : Fin s, 2 * u i * w j = 2 * u i * ∑ j : Fin s, w j :=
        fun i => by rw [Finset.mul_sum]
      simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum]
    linarith
  have hdot : dotProduct v v = (∑ i : Fin r, u i ^ 2) + (∑ j : Fin s, w j ^ 2) := by
    simp [dotProduct, Fintype.sum_sum_type, u, w, sq]
  change (∑ i : Fin r, ∑ i' : Fin r, (u i - u i') ^ 2) / 2 +
    ∑ i : Fin r, ∑ j : Fin s, (1 : ℝ) * (u i - w j) ^ 2 = _
  rw [h1, h2, hwsum, hdot]
  ring

/-- Bai's homotopy matrix `L_α = (1 - α) L_0 + α L_1`. -/
def Lα {r s : ℕ} (A : Fin r → Fin s → ℝ) (α : ℝ) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℝ :=
  (1 - α) • splitLap (fun _ _ => (1 : ℝ)) + α • splitLap A

lemma Lα_isHermitian {r s : ℕ} (A : Fin r → Fin s → ℝ) (α : ℝ) :
    (Lα A α).IsHermitian := by
  have h1 : ((1 - α) • splitLap (fun _ : Fin r => fun _ : Fin s => (1 : ℝ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      (splitLap_isHermitian (fun _ _ => (1 : ℝ))).eq]
  have h2 : (α • splitLap A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, (splitLap_isHermitian A).eq]
  exact h1.add h2

lemma Lα_mulVec_one {r s : ℕ} (A : Fin r → Fin s → ℝ) (α : ℝ) :
    (Lα A α).mulVec (fun _ => (1 : ℝ)) = 0 := by
  simp [Lα, Matrix.add_mulVec, Matrix.smul_mulVec, splitLap_mulVec_one]

lemma Lα_quad {r s : ℕ} (A : Fin r → Fin s → ℝ) (α : ℝ) (v : Fin r ⊕ Fin s → ℝ) :
    dotProduct v ((Lα A α).mulVec v) =
      (1 - α) * dotProduct v ((splitLap (fun _ _ => (1 : ℝ))).mulVec v) +
      α * dotProduct v ((splitLap A).mulVec v) := by
  simp [Lα, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]

/-- Upper bound `λ_r^(α) ≤ (1 - α) r + α δ` for `L_α` using the `s`-dimensional co-clique
    subspace `Q = {(0, w)}`. -/
lemma Lα_eig_r_le {r s : ℕ} (hs : 1 ≤ s) (A : Fin r → Fin s → ℝ) (α δ : ℝ)
    (hα0 : 0 ≤ α) (_hα1 : α ≤ 1) (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) :
    (Lα_isHermitian A α).eigenvalues₀ ⟨r, by simp; omega⟩ ≤ (1 - α) * (r : ℝ) + α * δ := by
  let Q : Submodule ℝ (Fin r ⊕ Fin s → ℝ) :=
    Submodule.span ℝ (Set.range (fun j : Fin s => fun x : Fin r ⊕ Fin s =>
      match x with | .inl _ => (0 : ℝ) | .inr j' => if j' = j then 1 else 0))
  have hQ_orth : ∀ a b : Fin s,
      dotProduct (fun x : Fin r ⊕ Fin s => match x with | .inl _ => (0 : ℝ) | .inr j' => if j' = a then 1 else 0)
        (fun x : Fin r ⊕ Fin s => match x with | .inl _ => (0 : ℝ) | .inr j' => if j' = b then 1 else 0) =
      if a = b then 1 else 0 := by
    intro a b
    simp only [dotProduct, Fintype.sum_sum_type, mul_zero, Finset.sum_const_zero, zero_add]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      apply Finset.sum_eq_zero; intro j _
      by_cases hja : j = a
      · subst hja; simp [hab]
      · simp [hja]
  have hdim : Module.finrank ℝ Q = s := finrank_span_orthonormal _ hQ_orth
  apply courant_fischer_le (Lα_isHermitian A α) ⟨r, by simp; omega⟩ ((1 - α) * (r : ℝ) + α * δ) Q
  · simp [hdim]; omega
  · intro v hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨w, rfl⟩ := hv
    have hvinl : ∀ i : Fin r, (∑ j : Fin s, w j •
        (fun x : Fin r ⊕ Fin s => match x with | .inl _ => (0 : ℝ) | .inr j' => if j' = j then 1 else 0)) (.inl i) = 0 := by
      intro i; simp
    have hvinr : ∀ j : Fin s, (∑ j' : Fin s, w j' •
        (fun x : Fin r ⊕ Fin s => match x with | .inl _ => (0 : ℝ) | .inr k => if k = j' then 1 else 0)) (.inr j) = w j := by
      intro j; simp [Finset.sum_ite_eq]
    rw [Lα_quad, splitLap_quad, splitLap_quad]
    simp_rw [hvinl, hvinr]
    have hdot : dotProduct (∑ j : Fin s, w j •
        (fun x : Fin r ⊕ Fin s => match x with | .inl _ => (0 : ℝ) | .inr j' => if j' = j then 1 else 0))
        (∑ j : Fin s, w j •
        (fun x : Fin r ⊕ Fin s => match x with | .inl _ => (0 : ℝ) | .inr j' => if j' = j then 1 else 0)) =
        ∑ j : Fin s, w j ^ 2 := by
      simp only [dotProduct, Fintype.sum_sum_type, hvinl, hvinr, mul_zero, Finset.sum_const_zero, zero_add, sq]
    rw [hdot]
    have h0 : (∑ _i : Fin r, ∑ _i' : Fin r, ((0 : ℝ) - 0) ^ 2) / 2 = 0 := by simp
    have hL0 : ∑ _i : Fin r, ∑ j : Fin s, (1 : ℝ) * (0 - w j) ^ 2 = (r : ℝ) * ∑ j : Fin s, w j ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hL1 : ∑ i : Fin r, ∑ j : Fin s, A i j * (0 - w j) ^ 2 ≤ δ * ∑ j : Fin s, w j ^ 2 := by
      have heq : ∑ i : Fin r, ∑ j : Fin s, A i j * (0 - w j) ^ 2 =
          ∑ j : Fin s, (∑ i : Fin r, A i j) * w j ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [heq, Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_right (hδ j) (sq_nonneg _)
    rw [h0, zero_add, hL0]
    nlinarith

/-- Lower bound `r ≤ λ_{r-2}(L_1)` when `r ≥ 2` and `A ≥ 0`, using the `(r-1)`-dimensional
    subspace `{(u, 0) | ∑ u = 0}`. -/
lemma L1_eig_r_sub_two_ge {r s : ℕ} (hr : 2 ≤ r) (A : Fin r → Fin s → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) :
    (r : ℝ) ≤ (splitLap_isHermitian A).eigenvalues₀ ⟨r - 2, by simp; omega⟩ := by
  let P0 : Submodule ℝ (Fin r ⊕ Fin s → ℝ) :=
    { carrier := {v | (∀ j : Fin s, v (.inr j) = 0) ∧ ∑ i : Fin r, v (.inl i) = 0}
      add_mem' := fun {u v} hu hv => ⟨fun j => by simp [hu.1 j, hv.1 j],
        by simp [Finset.sum_add_distrib, hu.2, hv.2]⟩
      zero_mem' := ⟨fun _ => rfl, by simp⟩
      smul_mem' := fun c {v} hv => ⟨fun j => by simp [hv.1 j],
        by simp [← Finset.mul_sum, hv.2]⟩ }
  -- P0 is the kernel of a linear map to Fin (s + 1) → ℝ, so finrank P0 ≥ (r + s) - (s + 1) = r - 1
  let Lmap : (Fin r ⊕ Fin s → ℝ) →ₗ[ℝ] (Fin s ⊕ Unit → ℝ) :=
    { toFun := fun v y => match y with | .inl j => v (.inr j) | .inr () => ∑ i : Fin r, v (.inl i)
      map_add' := fun u v => by ext y; cases y <;> simp [Finset.sum_add_distrib]
      map_smul' := fun c v => by ext y; cases y <;> simp [← Finset.mul_sum] }
  have hker : P0 = LinearMap.ker Lmap := by
    ext v
    simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
      LinearMap.mem_ker, funext_iff, Sum.forall, Pi.zero_apply, Lmap, LinearMap.coe_mk,
      AddHom.coe_mk, P0]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 ()⟩⟩
  have hdim : r - 1 ≤ Module.finrank ℝ P0 := by
    rw [hker]
    have hrn := LinearMap.finrank_range_add_finrank_ker Lmap
    have hdom : Module.finrank ℝ (Fin r ⊕ Fin s → ℝ) = r + s := by simp
    have hrng : Module.finrank ℝ (LinearMap.range Lmap) ≤ s + 1 := by
      calc Module.finrank ℝ (LinearMap.range Lmap) ≤ Module.finrank ℝ (Fin s ⊕ Unit → ℝ) :=
            Submodule.finrank_le _
        _ = s + 1 := by simp
    omega
  apply courant_fischer_ge (splitLap_isHermitian A) ⟨r - 2, by simp; omega⟩ (r : ℝ) P0 (by dsimp; omega)
  intro v ⟨hvinr, hsumu⟩
  rw [splitLap_quad]
  have hK : (∑ i : Fin r, ∑ i' : Fin r, (v (.inl i) - v (.inl i')) ^ 2) / 2 =
      (r : ℝ) * dotProduct v v := by
    have hdot : dotProduct v v = ∑ i : Fin r, v (.inl i) ^ 2 := by
      simp [dotProduct, Fintype.sum_sum_type, hvinr, sq]
    rw [hdot]
    have hexp : ∀ i i' : Fin r, (v (.inl i) - v (.inl i')) ^ 2 =
        v (.inl i) ^ 2 - 2 * v (.inl i) * v (.inl i') + v (.inl i') ^ 2 := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have s1 : ∑ i : Fin r, ∑ _i' : Fin r, v (.inl i) ^ 2 = (r : ℝ) * ∑ i : Fin r, v (.inl i) ^ 2 := by
      simp [Finset.mul_sum]
    have s2 : ∑ i : Fin r, ∑ i' : Fin r, 2 * v (.inl i) * v (.inl i') = 0 := by
      have : ∀ i, ∑ i' : Fin r, 2 * v (.inl i) * v (.inl i') =
          2 * v (.inl i) * ∑ i' : Fin r, v (.inl i') := fun i => by rw [Finset.mul_sum]
      simp_rw [this, hsumu, mul_zero, Finset.sum_const_zero]
    have s3 : ∑ _i : Fin r, ∑ i' : Fin r, v (.inl i') ^ 2 = (r : ℝ) * ∑ i : Fin r, v (.inl i) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hcut : 0 ≤ ∑ i : Fin r, ∑ j : Fin s, A i j * (v (.inl i) - v (.inr j)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (sq_nonneg _)
  linarith

/-- Bai's Lemma 6: if `λ_{r-1}(L_1) > r` or `λ_{r-1}(L_1) = r > δ`, then
    `λ_{r-1}^(α) > r` for all `α ∈ [0, 1)`, and `λ_r^(α) < λ_{r-1}^(α)` for all `α ∈ [0, 1]`. -/
lemma Lα_eig_gap {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (A : Fin r → Fin s → ℝ) (δ : ℝ)
    (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) (hδr : δ ≤ r)
    (hgap : (r : ℝ) < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ ∨
            ((splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ = r ∧ δ < r)) :
    (∀ α ∈ Set.Ico (0 : ℝ) 1, (r : ℝ) < (Lα_isHermitian A α).eigenvalues₀ ⟨r - 1, by simp; omega⟩) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      (Lα_isHermitian A α).eigenvalues₀ ⟨r, by simp; omega⟩ <
        (Lα_isHermitian A α).eigenvalues₀ ⟨r - 1, by simp; omega⟩) := by
  have hL1_ge_r : (r : ℝ) ≤ (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ := by
    rcases hgap with h | ⟨h, _⟩ <;> linarith
  have hL1_gt_δ : δ < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ := by
    rcases hgap with h | ⟨h, h2⟩ <;> linarith
  have hpart1 : ∀ α ∈ Set.Ico (0 : ℝ) 1,
      (r : ℝ) < (Lα_isHermitian A α).eigenvalues₀ ⟨r - 1, by simp; omega⟩ := by
    intro α ⟨hα0, hα1⟩
    let hL1 := splitLap_isHermitian A
    let u : Fin r → (Fin r ⊕ Fin s → ℝ) := fun a => eigVec₀ hL1 ⟨a.val, by simp; omega⟩
    have hu_orth : ∀ a b : Fin r, dotProduct (u a) (u b) = if a = b then 1 else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab; simpa [u] using dotProduct_eigVec₀ hL1 ⟨a.val, by simp; omega⟩ ⟨a.val, by simp; omega⟩
      · have hne : (⟨a.val, by simp; omega⟩ : Fin (Fintype.card (Fin r ⊕ Fin s))) ≠ ⟨b.val, by simp; omega⟩ :=
          fun h => hab (Fin.ext (Fin.mk.inj h))
        simpa [u, hab, hne] using dotProduct_eigVec₀ hL1 ⟨a.val, by simp; omega⟩ ⟨b.val, by simp; omega⟩
    have hu_sum0 : ∀ a : Fin r, ∑ x : Fin r ⊕ Fin s, u a x = 0 := by
      intro a
      have hge : (r : ℝ) ≤ hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ :=
        le_trans hL1_ge_r (hL1.eigenvalues₀_antitone (show (⟨a.val, by simp; omega⟩ : Fin _) ≤ ⟨r - 1, by simp; omega⟩ by
          change a.val ≤ r - 1; omega))
      have hpos : hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ ≠ 0 := by
        have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega); linarith
      have h1 : dotProduct (fun _ => (1 : ℝ)) ((splitLap A).mulVec (u a)) =
          hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ * ∑ x, u a x := by
        rw [show u a = eigVec₀ hL1 ⟨a.val, by simp; omega⟩ from rfl, mulVec_eigVec₀, dotProduct_smul, smul_eq_mul]
        simp only [dotProduct, one_mul]
      have h2 : dotProduct (fun _ => (1 : ℝ)) ((splitLap A).mulVec (u a)) = 0 := by
        have hT : (splitLap A)ᵀ = splitLap A := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hL1.eq
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, splitLap_mulVec_one, zero_dotProduct]
      exact (mul_eq_zero.mp (h1.symm.trans h2)).resolve_left hpos
    apply courant_fischer_gt (Lα_isHermitian A α) ⟨r - 1, by simp; omega⟩ (r : ℝ)
      (Submodule.span ℝ (Set.range u))
    · rw [finrank_span_orthonormal u hu_orth]; dsimp; omega
    · intro v hv hv0
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      have hv_sum0 : ∑ i : Fin r, (∑ a : Fin r, c a • u a) (.inl i) +
          ∑ j : Fin s, (∑ a : Fin r, c a • u a) (.inr j) = 0 := by
        rw [← Fintype.sum_sum_type]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro a _
        rw [← Finset.mul_sum, hu_sum0 a, mul_zero]
      have hL0 := splitLap_one_quad (∑ a : Fin r, c a • u a) hv_sum0
      have hL1_ge : hL1.eigenvalues₀ ⟨r - 1, by simp; omega⟩ *
          dotProduct (∑ a : Fin r, c a • u a) (∑ a : Fin r, c a • u a) ≤
          dotProduct (∑ a : Fin r, c a • u a) ((splitLap A).mulVec (∑ a : Fin r, c a • u a)) := by
        rw [quad_eq_sum_eigenvalues₀ hL1, parseval_eigVec₀ hL1, Finset.mul_sum]
        apply Finset.sum_le_sum; intro k _
        by_cases hk : k.val < r
        · exact mul_le_mul_of_nonneg_right (hL1.eigenvalues₀_antitone (by change k.val ≤ r - 1; omega)) (sq_nonneg _)
        · have h0 : dotProduct (∑ a : Fin r, c a • u a) (eigVec₀ hL1 k) = 0 := by
            rw [sum_dotProduct]
            apply Finset.sum_eq_zero; intro a _
            rw [smul_dotProduct, smul_eq_mul]
            have hne : (⟨a.val, by simp; omega⟩ : Fin _) ≠ k := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [dotProduct_eigVec₀ hL1 _ k, if_neg hne, mul_zero]
          simp [h0]
      rw [Lα_quad, hL0]
      have hdot_pos : 0 < dotProduct (∑ a : Fin r, c a • u a) (∑ a : Fin r, c a • u a) :=
        dotProduct_self_pos hv0
      by_cases hu_zero : ∀ i : Fin r, (∑ a : Fin r, c a • u a) (.inl i) = 0
      · -- Then v ∈ Q, so vᵀ L_1 v ≤ δ ‖v‖^2 < λ_{r-1}(L_1) ‖v‖^2, contradiction!
        exfalso
        have hL1_le : dotProduct (∑ a : Fin r, c a • u a) ((splitLap A).mulVec (∑ a : Fin r, c a • u a)) ≤
            δ * dotProduct (∑ a : Fin r, c a • u a) (∑ a : Fin r, c a • u a) := by
          rw [splitLap_quad]
          simp_rw [hu_zero]
          have h0 : (∑ _i : Fin r, ∑ _i' : Fin r, ((0 : ℝ) - 0) ^ 2) / 2 = 0 := by simp
          rw [h0, zero_add]
          have hdotQ : dotProduct (∑ a : Fin r, c a • u a) (∑ a : Fin r, c a • u a) =
              ∑ j : Fin s, ((∑ a : Fin r, c a • u a) (.inr j)) ^ 2 := by
            have hinl0 : ∑ i : Fin r, (∑ a : Fin r, c a • u a) (.inl i) * (∑ a : Fin r, c a • u a) (.inl i) = 0 := by
              apply Finset.sum_eq_zero; intro i _; rw [hu_zero i, mul_zero]
            rw [dotProduct, Fintype.sum_sum_type, hinl0, zero_add]
            apply Finset.sum_congr rfl; intro j _; ring
          rw [hdotQ, Finset.mul_sum]
          have heq : ∑ i : Fin r, ∑ j : Fin s, A i j * (0 - (∑ a : Fin r, c a • u a) (.inr j)) ^ 2 =
              ∑ j : Fin s, (∑ i : Fin r, A i j) * ((∑ a : Fin r, c a • u a) (.inr j)) ^ 2 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _; ring
          rw [heq]
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_right (hδ j) (sq_nonneg _)
        nlinarith
      · push Not at hu_zero
        obtain ⟨i0, hi0⟩ := hu_zero
        have hsq_pos : 0 < ∑ i : Fin r, ((∑ a : Fin r, c a • u a) (.inl i)) ^ 2 :=
          Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ i0, sq_pos_of_ne_zero hi0⟩
        have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
        have hsq2 : 0 ≤ (∑ i : Fin r, (∑ a : Fin r, c a • u a) (.inl i)) ^ 2 := sq_nonneg _
        have hL1_r : (r : ℝ) * dotProduct (∑ a : Fin r, c a • u a) (∑ a : Fin r, c a • u a) ≤
            dotProduct (∑ a : Fin r, c a • u a) ((splitLap A).mulVec (∑ a : Fin r, c a • u a)) :=
          le_trans (mul_le_mul_of_nonneg_right hL1_ge_r (le_of_lt hdot_pos)) hL1_ge
        have h1m : 0 < 1 - α := by linarith
        have hpos_extra : 0 < (1 - α) * ((s : ℝ) * ∑ i : Fin r, ((∑ a : Fin r, c a • u a) (.inl i)) ^ 2 +
            (∑ i : Fin r, (∑ a : Fin r, c a • u a) (.inl i)) ^ 2) := by
          apply mul_pos h1m
          nlinarith
        nlinarith
  refine ⟨hpart1, ?_⟩
  intro α ⟨hα0, hα1⟩
  have hle := Lα_eig_r_le hs A α δ hα0 hα1 hδ
  by_cases h1 : α = 1
  · subst h1
    have hL1eq : Lα A 1 = splitLap A := by simp [Lα]
    have h1' : (Lα_isHermitian A 1).eigenvalues₀ ⟨r - 1, by simp; omega⟩ =
        (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ := by
      congr 1
    linarith
  · have hlt : α < 1 := lt_of_le_of_ne hα1 h1
    have hgt := hpart1 α ⟨hα0, hlt⟩
    nlinarith

/-- Uniform Weyl Lipschitz bound for `α ↦ λ_k^(α)`. -/
lemma Lα_weyl {r s : ℕ} (A : Fin r → Fin s → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α β : ℝ, ∀ k : Fin (Fintype.card (Fin r ⊕ Fin s)),
      |(Lα_isHermitian A β).eigenvalues₀ k - (Lα_isHermitian A α).eigenvalues₀ k| ≤ C * |β - α| := by
  let D : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℝ := splitLap A - splitLap (fun _ _ => (1 : ℝ))
  let C : ℝ := ∑ x, ∑ y, |D x y|
  refine ⟨C, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro α β k
  apply weyl_abs_sub_le (Lα_isHermitian A β) (Lα_isHermitian A α) (C * |β - α|)
  intro v
  have hdiff : Lα A β - Lα A α = (β - α) • D := by
    ext x y; simp [Lα, D]; ring
  rw [hdiff, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul]
  have hD : |dotProduct v (D.mulVec v)| ≤ C * dotProduct v v := by
    have h1 : dotProduct v (D.mulVec v) = ∑ x, ∑ y, v x * (D x y * v y) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [h1]
    calc |∑ x, ∑ y, v x * (D x y * v y)|
        ≤ ∑ x, |∑ y, v x * (D x y * v y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, ∑ y, |v x * (D x y * v y)| := Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, ∑ y, |D x y| * dotProduct v v := by
          apply Finset.sum_le_sum; intro x _
          apply Finset.sum_le_sum; intro y _
          have hxy : |v x * (D x y * v y)| = |D x y| * (|v x| * |v y|) := by
            rw [abs_mul, abs_mul]; ring
          rw [hxy]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hsqx : |v x| ^ 2 ≤ dotProduct v v := by
            rw [sq_abs]
            exact Finset.single_le_sum (f := fun z => v z * v z) (fun z _ => mul_self_nonneg _) (Finset.mem_univ x) |> fun h => by simpa [sq, dotProduct] using h
          have hsqy : |v y| ^ 2 ≤ dotProduct v v := by
            rw [sq_abs]
            exact Finset.single_le_sum (f := fun z => v z * v z) (fun z _ => mul_self_nonneg _) (Finset.mem_univ y) |> fun h => by simpa [sq, dotProduct] using h
          nlinarith [sq_nonneg (|v x| - |v y|)]
      _ = C * dotProduct v v := by
          simp_rw [← Finset.sum_mul]; rfl
  have hnn : 0 ≤ |β - α| := abs_nonneg _
  nlinarith

/-- Top `r` orthonormal eigenvectors of `L_α`. -/
noncomputable def topFrame {r s : ℕ} (A : Fin r → Fin s → ℝ) (α : ℝ) (a : Fin r) :
    Fin r ⊕ Fin s → ℝ :=
  eigVec₀ (Lα_isHermitian A α) ⟨a.val, by simp; omega⟩

noncomputable def U1 {r s : ℕ} (A : Fin r → Fin s → ℝ) (α : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i a => topFrame A α a (.inl i)

noncomputable def U2 {r s : ℕ} (A : Fin r → Fin s → ℝ) (α : ℝ) : Matrix (Fin s) (Fin r) ℝ :=
  Matrix.of fun j a => topFrame A α a (.inr j)

/-- Bai's eigenspace graph matrix `V^(α) = U_2^(α) * (U_1^(α))⁻¹`. -/
noncomputable def Vmat {r s : ℕ} (A : Fin r → Fin s → ℝ) (α : ℝ) : Matrix (Fin s) (Fin r) ℝ :=
  U2 A α * (U1 A α)⁻¹

/-- Under the spectral gap hypothesis, no nonzero vector in the top `r` eigenspace of `L_α`
    can vanish on the clique `Fin r`. -/
lemma top_space_inter_Q_eq_zero {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (A : Fin r → Fin s → ℝ) (δ α : ℝ)
    (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) (hδr : δ ≤ r)
    (hgap : (r : ℝ) < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ ∨
            ((splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ = r ∧ δ < r))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (v : Fin r ⊕ Fin s → ℝ)
    (htop : ∀ k : Fin (Fintype.card (Fin r ⊕ Fin s)), r ≤ k.val →
      dotProduct v (eigVec₀ (Lα_isHermitian A α) k) = 0)
    (hinl : ∀ i : Fin r, v (.inl i) = 0) :
    v = 0 := by
  by_contra hv0
  have hpos : 0 < dotProduct v v := dotProduct_self_pos hv0
  have hLα := Lα_isHermitian A α
  -- Lower bound from v in top-r eigenspace
  have hge : hLα.eigenvalues₀ ⟨r - 1, by simp; omega⟩ * dotProduct v v ≤
      dotProduct v ((Lα A α).mulVec v) := by
    rw [quad_eq_sum_eigenvalues₀ hLα v, parseval_eigVec₀ hLα v, Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    by_cases hk : k.val < r
    · exact mul_le_mul_of_nonneg_right
        (hLα.eigenvalues₀_antitone (by change k.val ≤ r - 1; omega)) (sq_nonneg _)
    · rw [htop k (Nat.le_of_not_lt hk)]; simp
  -- Upper bound from v ∈ Q
  have hle : dotProduct v ((Lα A α).mulVec v) ≤ ((1 - α) * (r : ℝ) + α * δ) * dotProduct v v := by
    rw [Lα_quad, splitLap_quad, splitLap_quad]
    simp_rw [hinl]
    have h0 : (∑ _i : Fin r, ∑ _i' : Fin r, ((0 : ℝ) - 0) ^ 2) / 2 = 0 := by simp
    have hdot : dotProduct v v = ∑ j : Fin s, v (.inr j) ^ 2 := by
      simp [dotProduct, Fintype.sum_sum_type, hinl, sq]
    rw [h0, zero_add, hdot]
    have hL0 : ∑ _i : Fin r, ∑ j : Fin s, (1 : ℝ) * (0 - v (.inr j)) ^ 2 =
        (r : ℝ) * ∑ j : Fin s, v (.inr j) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hL1 : ∑ i : Fin r, ∑ j : Fin s, A i j * (0 - v (.inr j)) ^ 2 ≤
        δ * ∑ j : Fin s, v (.inr j) ^ 2 := by
      have heq : ∑ i : Fin r, ∑ j : Fin s, A i j * (0 - v (.inr j)) ^ 2 =
          ∑ j : Fin s, (∑ i : Fin r, A i j) * v (.inr j) ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [heq, Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_right (hδ j) (sq_nonneg _)
    rw [hL0]
    rcases hα with ⟨hα0, hα1⟩
    nlinarith
  -- Strict inequality ((1 - α) r + α δ) < λ_{r-1}^(α)
  have hstrict : (1 - α) * (r : ℝ) + α * δ < hLα.eigenvalues₀ ⟨r - 1, by simp; omega⟩ := by
    have ⟨hpart1, _⟩ := Lα_eig_gap hr hs A δ hδ hδr hgap
    by_cases h1 : α = 1
    · subst h1
      have h1' : hLα.eigenvalues₀ ⟨r - 1, by simp; omega⟩ =
          (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ := by
        have : Lα A 1 = splitLap A := by simp [Lα]
        congr 1
      rcases hgap with h | ⟨h, h2⟩ <;> linarith
    · have hlt : α < 1 := lt_of_le_of_ne hα.2 h1
      have hgt := hpart1 α ⟨hα.1, hlt⟩
      rcases hα with ⟨hα0, hα1⟩
      nlinarith
  nlinarith

/-- Any orthonormal `r`-frame in the top `r` eigenspace of `L_α` has invertible top `r×r` block. -/
lemma frame_top_det_ne_zero {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (A : Fin r → Fin s → ℝ) (δ α : ℝ)
    (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) (hδr : δ ≤ r)
    (hgap : (r : ℝ) < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ ∨
            ((splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ = r ∧ δ < r))
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (u : Fin r → (Fin r ⊕ Fin s → ℝ))
    (horth : ∀ a b : Fin r, dotProduct (u a) (u b) = if a = b then 1 else 0)
    (htop : ∀ a : Fin r, ∀ k : Fin (Fintype.card (Fin r ⊕ Fin s)), r ≤ k.val →
      dotProduct (u a) (eigVec₀ (Lα_isHermitian A α) k) = 0) :
    (Matrix.of fun (i a : Fin r) => u a (.inl i)).det ≠ 0 := by
  let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i a => u a (.inl i)
  intro hdet
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : Fin r ⊕ Fin s → ℝ := ∑ a : Fin r, c a • u a
  have hvinl : ∀ i : Fin r, v (.inl i) = 0 := by
    intro i
    have := congrFun hMc i
    simpa [v, M, Matrix.mulVec, dotProduct, mul_comm] using this
  have hvtop : ∀ k : Fin (Fintype.card (Fin r ⊕ Fin s)), r ≤ k.val →
      dotProduct v (eigVec₀ (Lα_isHermitian A α) k) = 0 := by
    intro k hk
    rw [show v = ∑ a : Fin r, c a • u a from rfl, sum_dotProduct]
    apply Finset.sum_eq_zero; intro a _
    rw [smul_dotProduct, smul_eq_mul, htop a k hk, mul_zero]
  have hv0 : v = 0 := top_space_inter_Q_eq_zero hr hs A δ α hδ hδr hgap hα v hvtop hvinl
  apply hc0
  ext a
  have hdot : dotProduct v (u a) = 0 := by rw [hv0, zero_dotProduct]
  rw [show v = ∑ b : Fin r, c b • u b from rfl, sum_dotProduct] at hdot
  have hval : ∑ b : Fin r, dotProduct (c b • u b) (u a) = c a := by
    simp_rw [smul_dotProduct, smul_eq_mul, horth, mul_ite, mul_one, mul_zero]
    simp
  exact hval.symm.trans hdot

lemma U1_det_ne_zero {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (A : Fin r → Fin s → ℝ) (δ α : ℝ)
    (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) (hδr : δ ≤ r)
    (hgap : (r : ℝ) < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ ∨
            ((splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ = r ∧ δ < r))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (U1 A α).det ≠ 0 := by
  apply frame_top_det_ne_zero hr hs A δ α hδ hδr hgap hα (topFrame A α)
  · intro a b
    by_cases hab : a = b
    · subst hab; simpa [topFrame] using dotProduct_eigVec₀ (Lα_isHermitian A α) ⟨a.val, by simp; omega⟩ ⟨a.val, by simp; omega⟩
    · have hne : (⟨a.val, by simp; omega⟩ : Fin (Fintype.card (Fin r ⊕ Fin s))) ≠ ⟨b.val, by simp; omega⟩ :=
        fun h => hab (Fin.ext (Fin.mk.inj h))
      simpa [topFrame, hab, hne] using dotProduct_eigVec₀ (Lα_isHermitian A α) ⟨a.val, by simp; omega⟩ ⟨b.val, by simp; omega⟩
  · intro a k hk
    have hne : (⟨a.val, by simp; omega⟩ : Fin (Fintype.card (Fin r ⊕ Fin s))) ≠ k := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simpa [topFrame, hne] using dotProduct_eigVec₀ (Lα_isHermitian A α) ⟨a.val, by simp; omega⟩ k

/-- Column `i` of `(I_r; V^(α))`. -/
noncomputable def Bcol {r s : ℕ} (W : Matrix (Fin s) (Fin r) ℝ) (i : Fin r) : Fin r ⊕ Fin s → ℝ :=
  fun x => match x with
    | .inl i' => if i' = i then 1 else 0
    | .inr j  => W j i

/-- Each column `Bcol (Vmat A α) i` lies in the top `r` eigenspace of `L_α`. -/
lemma Bcol_Vmat_mem_top {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (A : Fin r → Fin s → ℝ) (δ α : ℝ)
    (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) (hδr : δ ≤ r)
    (hgap : (r : ℝ) < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ ∨
            ((splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ = r ∧ δ < r))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (i : Fin r) :
    Bcol (Vmat A α) i = ∑ a : Fin r, ((U1 A α)⁻¹ a i) • topFrame A α a := by
  have hunit : IsUnit (U1 A α).det := isUnit_iff_ne_zero.mpr (U1_det_ne_zero hr hs A δ α hδ hδr hgap hα)
  have hmul : U1 A α * (U1 A α)⁻¹ = 1 := Matrix.mul_nonsing_inv (U1 A α) hunit
  ext x
  cases x with
  | inl i' =>
    have h := congrFun (congrFun hmul i') i
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [Bcol, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h]
    apply Finset.sum_congr rfl; intro a _
    simp only [U1, Matrix.of_apply]; ring
  | inr j =>
    simp only [Bcol, Vmat, Matrix.mul_apply, U2, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro a _; ring

lemma Bcol_Vmat_orth_bot {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (A : Fin r → Fin s → ℝ) (δ α : ℝ)
    (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) (hδr : δ ≤ r)
    (hgap : (r : ℝ) < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ ∨
            ((splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ = r ∧ δ < r))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (i : Fin r)
    (k : Fin (Fintype.card (Fin r ⊕ Fin s))) (hk : r ≤ k.val) :
    dotProduct (Bcol (Vmat A α) i) (eigVec₀ (Lα_isHermitian A α) k) = 0 := by
  rw [Bcol_Vmat_mem_top hr hs A δ α hδ hδr hgap hα i, sum_dotProduct]
  apply Finset.sum_eq_zero; intro a _
  rw [smul_dotProduct, smul_eq_mul]
  have hne : (⟨a.val, by simp; omega⟩ : Fin (Fintype.card (Fin r ⊕ Fin s))) ≠ k := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [show topFrame A α a = eigVec₀ (Lα_isHermitian A α) ⟨a.val, by simp; omega⟩ from rfl,
    dotProduct_eigVec₀, if_neg hne, mul_zero]

/-- Uniqueness of `Vmat A α`: any `W` whose columns `(I_r; W)` are orthogonal to the bottom `s`
    eigenvectors equals `Vmat A α`. -/
lemma Vmat_eq_of_orth_bot {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (A : Fin r → Fin s → ℝ) (δ α : ℝ)
    (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) (hδr : δ ≤ r)
    (hgap : (r : ℝ) < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ ∨
            ((splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ = r ∧ δ < r))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (W : Matrix (Fin s) (Fin r) ℝ)
    (horth : ∀ i : Fin r, ∀ k : Fin (Fintype.card (Fin r ⊕ Fin s)), r ≤ k.val →
      dotProduct (Bcol W i) (eigVec₀ (Lα_isHermitian A α) k) = 0) :
    W = Vmat A α := by
  ext j i
  have hdiff : Bcol W i - Bcol (Vmat A α) i = 0 := by
    apply top_space_inter_Q_eq_zero hr hs A δ α hδ hδr hgap hα
    · intro k hk
      rw [sub_dotProduct, horth i k hk, Bcol_Vmat_orth_bot hr hs A δ α hδ hδr hgap hα i k hk, sub_zero]
    · intro i'; simp [Bcol]
  have := congrFun hdiff (.inr j)
  simp only [Pi.sub_apply, Pi.zero_apply, Bcol] at this
  linarith

/-- At `α = 0`, `Vmat A 0` has every entry equal to `-1 / s`. -/
lemma Vmat_zero {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (A : Fin r → Fin s → ℝ) (δ : ℝ)
    (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) (hδr : δ ≤ r)
    (hgap : (r : ℝ) < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ ∨
            ((splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ = r ∧ δ < r)) :
    Vmat A 0 = Matrix.of fun (_ : Fin s) (_ : Fin r) => -(1 / (s : ℝ)) := by
  symm
  let W : Matrix (Fin s) (Fin r) ℝ := Matrix.of fun _ _ => -(1 / (s : ℝ))
  apply Vmat_eq_of_orth_bot hr hs A δ 0 hδ hδr hgap (by constructor <;> norm_num) W
  intro i k hk
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heig : (Lα A 0).mulVec (Bcol W i) = ((r : ℝ) + (s : ℝ)) • Bcol W i := by
    ext x
    have hL0 : Lα A 0 = splitLap (fun _ _ => (1 : ℝ)) := by simp [Lα]
    rw [hL0]
    cases x with
    | inl i' =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, splitLap, Matrix.of_apply,
        Bcol, W, Pi.smul_apply, smul_eq_mul]
      have h1 : ∑ a : Fin r, (if i' = a then ((r : ℝ) - 1) + ∑ _j : Fin s, (1 : ℝ) else -1) *
          (if a = i then (1 : ℝ) else 0) =
          if i' = i then ((r : ℝ) - 1) + (s : ℝ) else -1 := by
        simp [Finset.sum_ite_eq']
      have h2 : ∑ _j : Fin s, (-1 : ℝ) * -(1 / (s : ℝ)) = 1 := by
        simp [Finset.sum_const, nsmul_eq_mul]; field_simp
      rw [h1, h2]
      by_cases h : i' = i <;> (simp [h]; try ring)
    | inr j =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, splitLap, Matrix.of_apply,
        Bcol, W, Pi.smul_apply, smul_eq_mul]
      have h1 : ∑ a : Fin r, (-1 : ℝ) * (if a = i then (1 : ℝ) else 0) = -1 := by
        simp [Finset.sum_ite_eq']
      have h2 : ∑ j' : Fin s, (if j = j' then ∑ _i : Fin r, (1 : ℝ) else 0) * -(1 / (s : ℝ)) =
          (r : ℝ) * -(1 / (s : ℝ)) := by
        simp [Finset.sum_ite_eq]
      rw [h1, h2]; field_simp; ring
  have hL0h := Lα_isHermitian A 0
  have h1 : dotProduct ((Lα A 0).mulVec (Bcol W i)) (eigVec₀ hL0h k) =
      ((r : ℝ) + (s : ℝ)) * dotProduct (Bcol W i) (eigVec₀ hL0h k) := by
    rw [heig, smul_dotProduct, smul_eq_mul]
  have h2 : dotProduct ((Lα A 0).mulVec (Bcol W i)) (eigVec₀ hL0h k) =
      hL0h.eigenvalues₀ k * dotProduct (Bcol W i) (eigVec₀ hL0h k) := by
    have hT : (Lα A 0)ᵀ = Lα A 0 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hL0h.eq
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT,
      mulVec_eigVec₀, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have hle : hL0h.eigenvalues₀ k ≤ (r : ℝ) := by
    calc hL0h.eigenvalues₀ k ≤ hL0h.eigenvalues₀ ⟨r, by simp; omega⟩ :=
          hL0h.eigenvalues₀_antitone (by exact hk)
      _ ≤ (1 - 0) * (r : ℝ) + 0 * δ := Lα_eig_r_le hs A 0 δ le_rfl (by norm_num) hδ
      _ = (r : ℝ) := by ring
  have hne : ((r : ℝ) + (s : ℝ)) - hL0h.eigenvalues₀ k ≠ 0 := by
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    linarith
  have hprod : (((r : ℝ) + (s : ℝ)) - hL0h.eigenvalues₀ k) * dotProduct (Bcol W i) (eigVec₀ hL0h k) = 0 := by
    linarith
  exact (mul_eq_zero.mp hprod).resolve_left hne

/-- Every column of `Vmat A α` sums to `-1`. -/
lemma Vmat_col_sum {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (A : Fin r → Fin s → ℝ) (δ α : ℝ)
    (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) (hδr : δ ≤ r)
    (hgap : (r : ℝ) < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ ∨
            ((splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ = r ∧ δ < r))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (i : Fin r) :
    ∑ j : Fin s, Vmat A α j i = -1 := by
  have hLα := Lα_isHermitian A α
  have hge_r : (r : ℝ) ≤ hLα.eigenvalues₀ ⟨r - 1, by simp; omega⟩ := by
    have ⟨hpart1, _⟩ := Lα_eig_gap hr hs A δ hδ hδr hgap
    by_cases h1 : α = 1
    · subst h1
      have h1' : hLα.eigenvalues₀ ⟨r - 1, by simp; omega⟩ =
          (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ := by
        have : Lα A 1 = splitLap A := by simp [Lα]
        congr 1
      rcases hgap with h | ⟨h, _⟩ <;> linarith
    · exact le_of_lt (hpart1 α ⟨hα.1, lt_of_le_of_ne hα.2 h1⟩)
  have htop_sum0 : ∀ a : Fin r, ∑ x : Fin r ⊕ Fin s, topFrame A α a x = 0 := by
    intro a
    have hge : (r : ℝ) ≤ hLα.eigenvalues₀ ⟨a.val, by simp; omega⟩ :=
      le_trans hge_r (hLα.eigenvalues₀_antitone (by change a.val ≤ r - 1; omega))
    have hpos : hLα.eigenvalues₀ ⟨a.val, by simp; omega⟩ ≠ 0 := by
      have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega); linarith
    have h1 : dotProduct (fun _ => (1 : ℝ)) ((Lα A α).mulVec (topFrame A α a)) =
        hLα.eigenvalues₀ ⟨a.val, by simp; omega⟩ * ∑ x, topFrame A α a x := by
      rw [show topFrame A α a = eigVec₀ hLα ⟨a.val, by simp; omega⟩ from rfl,
        mulVec_eigVec₀, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, one_mul]
    have h2 : dotProduct (fun _ => (1 : ℝ)) ((Lα A α).mulVec (topFrame A α a)) = 0 := by
      have hT : (Lα A α)ᵀ = Lα A α := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hLα.eq
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, Lα_mulVec_one, zero_dotProduct]
    exact (mul_eq_zero.mp (h1.symm.trans h2)).resolve_left hpos
  have hcol0 : ∑ x : Fin r ⊕ Fin s, Bcol (Vmat A α) i x = 0 := by
    rw [Bcol_Vmat_mem_top hr hs A δ α hδ hδr hgap hα i]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro a _
    rw [← Finset.mul_sum, htop_sum0 a, mul_zero]
  rw [Fintype.sum_sum_type] at hcol0
  have h1 : ∑ i' : Fin r, Bcol (Vmat A α) i (.inl i') = 1 := by
    simp [Bcol]
  have h2 : ∑ j : Fin s, Bcol (Vmat A α) i (.inr j) = ∑ j : Fin s, Vmat A α j i := rfl
  linarith

/-- The compressed `r×r` matrix `X_α` such that `L_α * (I_r; V_α) = (I_r; V_α) * X_α`. -/
noncomputable def Xmat {r s : ℕ} (A : Fin r → Fin s → ℝ) (α : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i' i =>
    (if i' = i then (r : ℝ) + (1 - α) * (s : ℝ) + α * ∑ j : Fin s, A i j else 0) +
    α * ∑ j' : Fin s, (1 - A i' j') * Vmat A α j' i

/-- Invariance identity `L_α * Bcol(V_α, i) = ∑ i', X_α(i', i) • Bcol(V_α, i')`. -/
lemma Lα_mulVec_Bcol {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (A : Fin r → Fin s → ℝ) (δ α : ℝ)
    (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) (hδr : δ ≤ r)
    (hgap : (r : ℝ) < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ ∨
            ((splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ = r ∧ δ < r))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (i : Fin r) :
    (Lα A α).mulVec (Bcol (Vmat A α) i) =
      ∑ i' : Fin r, Xmat A α i' i • Bcol (Vmat A α) i' := by
  have hcsum := Vmat_col_sum hr hs A δ α hδ hδr hgap hα i
  have hinl_eq : ∀ i' : Fin r, ((Lα A α).mulVec (Bcol (Vmat A α) i)) (.inl i') = Xmat A α i' i := by
    intro i'
    rw [Lα, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, splitLap, Matrix.of_apply, Bcol]
    have h1 : ∑ a : Fin r, (if i' = a then ((r : ℝ) - 1) + ∑ _j : Fin s, (1 : ℝ) else -1) *
        (if a = i then (1 : ℝ) else 0) = if i' = i then ((r : ℝ) - 1) + (s : ℝ) else -1 := by
      simp [Finset.sum_ite_eq']
    have h2 : ∑ a : Fin r, (if i' = a then ((r : ℝ) - 1) + ∑ j : Fin s, A i' j else -1) *
        (if a = i then (1 : ℝ) else 0) = if i' = i then ((r : ℝ) - 1) + ∑ j : Fin s, A i j else -1 := by
      by_cases h : i' = i
      · subst h; simp [Finset.sum_ite_eq']
      · simp [Finset.sum_ite_eq', h]
    have h3 : ∑ j' : Fin s, (-1 : ℝ) * Vmat A α j' i = 1 := by
      have : ∑ j' : Fin s, (-1 : ℝ) * Vmat A α j' i = -(∑ j' : Fin s, Vmat A α j' i) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro _ _; ring
      rw [this, hcsum]; ring
    have h4 : ∑ j' : Fin s, -A i' j' * Vmat A α j' i =
        1 + ∑ j' : Fin s, (1 - A i' j') * Vmat A α j' i := by
      have hpt : ∀ j' : Fin s, (1 - A i' j') * Vmat A α j' i =
          Vmat A α j' i + (-A i' j' * Vmat A α j' i) := fun j' => by ring
      simp_rw [hpt, Finset.sum_add_distrib, hcsum]; ring
    rw [h1, h2, h3, h4]
    simp only [Xmat, Matrix.of_apply]
    by_cases h : i' = i
    · simp [h]; ring
    · simp [h]
  -- Difference lies in top eigenspace and vanishes on `.inl`, hence is 0!
  have hdiff0 : (Lα A α).mulVec (Bcol (Vmat A α) i) -
      ∑ i' : Fin r, Xmat A α i' i • Bcol (Vmat A α) i' = 0 := by
    apply top_space_inter_Q_eq_zero hr hs A δ α hδ hδr hgap hα
    · intro k hk
      rw [sub_dotProduct, sum_dotProduct]
      have ht1 : dotProduct ((Lα A α).mulVec (Bcol (Vmat A α) i)) (eigVec₀ (Lα_isHermitian A α) k) = 0 := by
        have hT : (Lα A α)ᵀ = Lα A α := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Lα_isHermitian A α).eq
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT,
          mulVec_eigVec₀, smul_dotProduct, smul_eq_mul, dotProduct_comm,
          Bcol_Vmat_orth_bot hr hs A δ α hδ hδr hgap hα i k hk, mul_zero]
      have ht2 : ∑ i' : Fin r, dotProduct (Xmat A α i' i • Bcol (Vmat A α) i')
          (eigVec₀ (Lα_isHermitian A α) k) = 0 := by
        apply Finset.sum_eq_zero; intro i' _
        rw [smul_dotProduct, smul_eq_mul, Bcol_Vmat_orth_bot hr hs A δ α hδ hδr hgap hα i' k hk, mul_zero]
      linarith
    · intro i'
      simp only [Pi.sub_apply, hinl_eq i', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Bcol,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  exact sub_eq_zero.mp hdiff0

/-- Bai's quadratic entrywise equation `(*)` for `Vmat A α`. -/
lemma Vmat_quad_eq {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (A : Fin r → Fin s → ℝ) (δ α : ℝ)
    (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) (hδr : δ ≤ r)
    (hgap : (r : ℝ) < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ ∨
            ((splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ = r ∧ δ < r))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (j : Fin s) (i : Fin r) :
    ((1 - α) * (s : ℝ) + α * ((r : ℝ) + ∑ j' : Fin s, A i j')) * Vmat A α j i =
      -(1 - α) - α * A i j + α * (∑ i' : Fin r, A i' j) * Vmat A α j i -
      α * ∑ i' : Fin r, ∑ j' : Fin s, (1 - A i' j') * Vmat A α j i' * Vmat A α j' i := by
  have heq := congrFun (Lα_mulVec_Bcol hr hs A δ α hδ hδr hgap hα i) (.inr j)
  -- LHS at .inr j
  have hlhs : ((Lα A α).mulVec (Bcol (Vmat A α) i)) (.inr j) =
      -(1 - α) - α * A i j + ((1 - α) * (r : ℝ) + α * ∑ i' : Fin r, A i' j) * Vmat A α j i := by
    rw [Lα, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, splitLap, Matrix.of_apply, Bcol]
    have h1 : ∑ a : Fin r, (-1 : ℝ) * (if a = i then (1 : ℝ) else 0) = -1 := by simp [Finset.sum_ite_eq']
    have h2 : ∑ a : Fin r, -A a j * (if a = i then (1 : ℝ) else 0) = -A i j := by simp [Finset.sum_ite_eq']
    have h3 : ∑ j' : Fin s, (if j = j' then ∑ _a : Fin r, (1 : ℝ) else 0) * Vmat A α j' i =
        (r : ℝ) * Vmat A α j i := by
      have : ∀ j' : Fin s, (if j = j' then ∑ _a : Fin r, (1 : ℝ) else 0) * Vmat A α j' i =
          if j' = j then (r : ℝ) * Vmat A α j i else 0 := by
        intro j'; by_cases h : j = j'
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [this]; simp
    have h4 : ∑ j' : Fin s, (if j = j' then ∑ a : Fin r, A a j else 0) * Vmat A α j' i =
        (∑ a : Fin r, A a j) * Vmat A α j i := by
      have : ∀ j' : Fin s, (if j = j' then ∑ a : Fin r, A a j else 0) * Vmat A α j' i =
          if j' = j then (∑ a : Fin r, A a j) * Vmat A α j i else 0 := by
        intro j'; by_cases h : j = j'
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [this]; simp
    rw [h1, h2, h3, h4]; ring
  -- RHS at .inr j
  have hrhs : (∑ i' : Fin r, Xmat A α i' i • Bcol (Vmat A α) i') (.inr j) =
      ((r : ℝ) + (1 - α) * (s : ℝ) + α * ∑ j' : Fin s, A i j') * Vmat A α j i +
      α * ∑ i' : Fin r, ∑ j' : Fin s, (1 - A i' j') * Vmat A α j i' * Vmat A α j' i := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Bcol, Xmat, Matrix.of_apply]
    have hpt : ∀ i' : Fin r,
        ((if i' = i then (r : ℝ) + (1 - α) * (s : ℝ) + α * ∑ j' : Fin s, A i j' else 0) +
         α * ∑ j' : Fin s, (1 - A i' j') * Vmat A α j' i) * Vmat A α j i' =
        (if i' = i then ((r : ℝ) + (1 - α) * (s : ℝ) + α * ∑ j' : Fin s, A i j') * Vmat A α j i else 0) +
        α * ∑ j' : Fin s, (1 - A i' j') * Vmat A α j i' * Vmat A α j' i := by
      intro i'
      rw [add_mul]
      congr 1
      · by_cases h : i' = i
        · subst h; simp
        · simp [h]
      · rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j' _; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  rw [hlhs, hrhs] at heq
  linarith

/-- Continuity of `α ↦ Vmat A α j i` on `[0, 1]` via compactness of orthonormal `r`-frames and Weyl. -/
lemma Vmat_continuousOn {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (A : Fin r → Fin s → ℝ) (δ : ℝ)
    (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) (hδr : δ ≤ r)
    (hgap : (r : ℝ) < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ ∨
            ((splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ = r ∧ δ < r))
    (j : Fin s) (i : Fin r) :
    ContinuousOn (fun α => Vmat A α j i) (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  rw [continuous_iff_seqContinuous]
  intro seq t ht
  -- Prove convergence by contradiction: if not tending to Vmat A t j i, take subsequence ε-away
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hsub : ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ m, ε ≤ dist (Vmat A (seq (ns m)).1 j i) (Vmat A t.1 j i) := by
    let f : ℕ → ℕ := Nat.rec (Classical.choose (hbad 0)) fun k prev =>
      Classical.choose (hbad (prev + 1))
    have hf_ge : ∀ m, ∀ k, k < m → f k < f m := by
      intro m
      induction m with
      | zero => intro k hk; omega
      | succ m ih =>
        intro k hk
        have hstep : f m + 1 ≤ f (m + 1) := (Classical.choose_spec (hbad (f m + 1))).1
        by_cases hkm : k = m
        · subst hkm; omega
        · exact lt_of_lt_of_le (ih k (by omega)) (by omega)
    refine ⟨f, fun a b hab => hf_ge b a hab, fun m => ?_⟩
    cases m with
    | zero => exact (Classical.choose_spec (hbad 0)).2
    | succ m => exact (Classical.choose_spec (hbad (f m + 1))).2
  obtain ⟨ns, hns_mono, hns_far⟩ := hsub
  -- Compact hypercube [-1, 1]^(Fin r × (Fin r ⊕ Fin s)) contains every topFrame
  let K : Set (Fin r → (Fin r ⊕ Fin s → ℝ)) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  let frm : ℕ → (Fin r → (Fin r ⊕ Fin s → ℝ)) := fun m a x => topFrame A (seq (ns m)).1 a x
  have hfrm_mem : ∀ m, frm m ∈ K := by
    intro m a _ x _
    have hnorm : dotProduct (topFrame A (seq (ns m)).1 a) (topFrame A (seq (ns m)).1 a) = 1 := by
      simpa [topFrame] using dotProduct_eigVec₀ (Lα_isHermitian A (seq (ns m)).1) ⟨a.val, by simp; omega⟩ ⟨a.val, by simp; omega⟩
    have hsq : (frm m a x) ^ 2 ≤ 1 := by
      rw [← hnorm]
      exact Finset.single_le_sum (f := fun z => topFrame A (seq (ns m)).1 a z * topFrame A (seq (ns m)).1 a z)
        (fun z _ => mul_self_nonneg _) (Finset.mem_univ x) |> fun h => by simpa [sq, dotProduct, frm] using h
    constructor <;> nlinarith
  obtain ⟨uBar, _, φ, hφ_mono, huBar_tendsto⟩ := hK.tendsto_subseq hfrm_mem
  let idx : ℕ → ℕ := fun m => ns (φ m)
  have hidx_tendsto : Filter.Tendsto (fun m => (seq (idx m)).1) Filter.atTop (nhds t.1) := by
    have h1 : Filter.Tendsto (fun m => seq (idx m)) Filter.atTop (nhds t) :=
      ht.comp (hns_mono.tendsto_atTop.comp hφ_mono.tendsto_atTop)
    exact (continuous_subtype_val.tendsto t).comp h1
  have hu_coord : ∀ a x, Filter.Tendsto (fun m => topFrame A (seq (idx m)).1 a x) Filter.atTop (nhds (uBar a x)) := by
    intro a x
    exact ((continuous_apply x).comp (continuous_apply a)).continuousAt.tendsto.comp huBar_tendsto
  -- Eigenvalues converge by Weyl
  obtain ⟨Cw, _, hCw⟩ := Lα_weyl A
  have heig_tendsto : ∀ a : Fin r,
      Filter.Tendsto (fun m => (Lα_isHermitian A (seq (idx m)).1).eigenvalues₀ ⟨a.val, by simp; omega⟩)
        Filter.atTop (nhds ((Lα_isHermitian A t.1).eigenvalues₀ ⟨a.val, by simp; omega⟩)) := by
    intro a
    rw [Metric.tendsto_atTop]
    intro η hη
    rw [Metric.tendsto_atTop] at hidx_tendsto
    obtain ⟨N, hN⟩ := hidx_tendsto (η / (Cw + 1)) (div_pos hη (by linarith))
    refine ⟨N, fun m hm => ?_⟩
    have h1 := hN m hm
    rw [Real.dist_eq] at h1 ⊢
    have h2 := hCw t.1 (seq (idx m)).1 ⟨a.val, by simp; omega⟩
    have hpos : 0 < Cw + 1 := by linarith
    have h3 : Cw * |(seq (idx m)).1 - t.1| < η := by
      have : |(seq (idx m)).1 - t.1| * (Cw + 1) < η := (lt_div_iff₀ hpos).mp h1
      nlinarith [abs_nonneg ((seq (idx m)).1 - t.1)]
    linarith
  -- Limit frame uBar is orthonormal
  have huBar_orth : ∀ a b : Fin r, dotProduct (uBar a) (uBar b) = if a = b then 1 else 0 := by
    intro a b
    have hlim : Filter.Tendsto (fun m => dotProduct (topFrame A (seq (idx m)).1 a) (topFrame A (seq (idx m)).1 b))
        Filter.atTop (nhds (dotProduct (uBar a) (uBar b))) := by
      simp only [dotProduct]
      exact tendsto_finsetSum _ fun x _ => (hu_coord a x).mul (hu_coord b x)
    have hconst : ∀ m, dotProduct (topFrame A (seq (idx m)).1 a) (topFrame A (seq (idx m)).1 b) =
        if a = b then 1 else 0 := by
      intro m
      by_cases hab : a = b
      · subst hab; simpa [topFrame] using dotProduct_eigVec₀ (Lα_isHermitian A (seq (idx m)).1) ⟨a.val, by simp; omega⟩ ⟨a.val, by simp; omega⟩
      · have hne : (⟨a.val, by simp; omega⟩ : Fin (Fintype.card (Fin r ⊕ Fin s))) ≠ ⟨b.val, by simp; omega⟩ :=
          fun h => hab (Fin.ext (Fin.mk.inj h))
        simpa [topFrame, hab, hne] using dotProduct_eigVec₀ (Lα_isHermitian A (seq (idx m)).1) ⟨a.val, by simp; omega⟩ ⟨b.val, by simp; omega⟩
    simp_rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- Limit frame uBar consists of eigenvectors of Lα A t.1
  have huBar_eig : ∀ a : Fin r, (Lα A t.1).mulVec (uBar a) =
      (Lα_isHermitian A t.1).eigenvalues₀ ⟨a.val, by simp; omega⟩ • uBar a := by
    intro a
    ext x
    have hlhs : Filter.Tendsto (fun m => ((Lα A (seq (idx m)).1).mulVec (topFrame A (seq (idx m)).1 a)) x)
        Filter.atTop (nhds (((Lα A t.1).mulVec (uBar a)) x)) := by
      simp only [Matrix.mulVec, dotProduct]
      refine tendsto_finsetSum _ fun y _ => ?_
      have hLentry : Filter.Tendsto (fun m => Lα A (seq (idx m)).1 x y) Filter.atTop (nhds (Lα A t.1 x y)) := by
        simp only [Lα, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact ((tendsto_const_nhds.sub hidx_tendsto).mul tendsto_const_nhds).add (hidx_tendsto.mul tendsto_const_nhds)
      exact hLentry.mul (hu_coord a y)
    have hrhs : Filter.Tendsto (fun m => (Lα_isHermitian A (seq (idx m)).1).eigenvalues₀ ⟨a.val, by simp; omega⟩ *
        topFrame A (seq (idx m)).1 a x) Filter.atTop
        (nhds ((Lα_isHermitian A t.1).eigenvalues₀ ⟨a.val, by simp; omega⟩ * uBar a x)) :=
      (heig_tendsto a).mul (hu_coord a x)
    have heq_m : ∀ m, ((Lα A (seq (idx m)).1).mulVec (topFrame A (seq (idx m)).1 a)) x =
        (Lα_isHermitian A (seq (idx m)).1).eigenvalues₀ ⟨a.val, by simp; omega⟩ *
          topFrame A (seq (idx m)).1 a x := by
      intro m
      have := congrFun (mulVec_eigVec₀ (Lα_isHermitian A (seq (idx m)).1) ⟨a.val, by simp; omega⟩) x
      simpa [topFrame, Pi.smul_apply, smul_eq_mul] using this
    simp_rw [heq_m] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  -- Each uBar a is orthogonal to bottom eigenvectors of Lα A t.1
  have huBar_top : ∀ a : Fin r, ∀ k : Fin (Fintype.card (Fin r ⊕ Fin s)), r ≤ k.val →
      dotProduct (uBar a) (eigVec₀ (Lα_isHermitian A t.1) k) = 0 := by
    intro a k hk
    have hLt := Lα_isHermitian A t.1
    have h1 : dotProduct ((Lα A t.1).mulVec (uBar a)) (eigVec₀ hLt k) =
        hLt.eigenvalues₀ ⟨a.val, by simp; omega⟩ * dotProduct (uBar a) (eigVec₀ hLt k) := by
      rw [huBar_eig a, smul_dotProduct, smul_eq_mul]
    have h2 : dotProduct ((Lα A t.1).mulVec (uBar a)) (eigVec₀ hLt k) =
        hLt.eigenvalues₀ k * dotProduct (uBar a) (eigVec₀ hLt k) := by
      have hT : (Lα A t.1)ᵀ = Lα A t.1 := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hLt.eq
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT,
        mulVec_eigVec₀, smul_dotProduct, smul_eq_mul, dotProduct_comm]
    have ⟨_, hgap_all⟩ := Lα_eig_gap hr hs A δ hδ hδr hgap
    have hstrict : hLt.eigenvalues₀ k < hLt.eigenvalues₀ ⟨a.val, by simp; omega⟩ := by
      calc hLt.eigenvalues₀ k ≤ hLt.eigenvalues₀ ⟨r, by simp; omega⟩ :=
            hLt.eigenvalues₀_antitone (by exact hk)
        _ < hLt.eigenvalues₀ ⟨r - 1, by simp; omega⟩ := hgap_all t.1 t.2
        _ ≤ hLt.eigenvalues₀ ⟨a.val, by simp; omega⟩ :=
            hLt.eigenvalues₀_antitone (by change a.val ≤ r - 1; omega)
    have hne : hLt.eigenvalues₀ ⟨a.val, by simp; omega⟩ - hLt.eigenvalues₀ k ≠ 0 := by linarith
    have hprod : (hLt.eigenvalues₀ ⟨a.val, by simp; omega⟩ - hLt.eigenvalues₀ k) *
        dotProduct (uBar a) (eigVec₀ hLt k) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left hne
  -- Therefore U1Bar is invertible and U2Bar * U1Bar⁻¹ = Vmat A t.1
  let U1Bar : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i' a => uBar a (.inl i')
  let U2Bar : Matrix (Fin s) (Fin r) ℝ := Matrix.of fun j' a => uBar a (.inr j')
  have hdetBar : U1Bar.det ≠ 0 :=
    frame_top_det_ne_zero hr hs A δ t.1 hδ hδr hgap t.2 uBar huBar_orth huBar_top
  have hW_eq : U2Bar * U1Bar⁻¹ = Vmat A t.1 := by
    apply Vmat_eq_of_orth_bot hr hs A δ t.1 hδ hδr hgap t.2 (U2Bar * U1Bar⁻¹)
    intro i0 k hk
    have hmul : U1Bar * U1Bar⁻¹ = 1 := Matrix.mul_nonsing_inv U1Bar (isUnit_iff_ne_zero.mpr hdetBar)
    have hcol : Bcol (U2Bar * U1Bar⁻¹) i0 = ∑ a : Fin r, (U1Bar⁻¹ a i0) • uBar a := by
      ext x
      cases x with
      | inl i' =>
        have h := congrFun (congrFun hmul i') i0
        simp only [Matrix.mul_apply, U1Bar, Matrix.of_apply, Matrix.one_apply] at h
        simp only [Bcol, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← h]; apply Finset.sum_congr rfl; intro a _; ring
      | inr j' =>
        simp only [Bcol, Matrix.mul_apply, U2Bar, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl; intro a _; ring
    rw [hcol, sum_dotProduct]
    apply Finset.sum_eq_zero; intro a _
    rw [smul_dotProduct, smul_eq_mul, huBar_top a k hk, mul_zero]
  -- Continuity of det and adjugate gives Vmat A (seq (idx m)).1 j i → (U2Bar * U1Bar⁻¹) j i = Vmat A t.1 j i
  have hU1_tendsto : Filter.Tendsto (fun m => U1 A (seq (idx m)).1) Filter.atTop (nhds U1Bar) := by
    refine tendsto_pi_nhds.mpr fun i' => tendsto_pi_nhds.mpr fun a => ?_
    exact hu_coord a (.inl i')
  have hdet_tendsto : Filter.Tendsto (fun m => (U1 A (seq (idx m)).1).det) Filter.atTop (nhds U1Bar.det) :=
    (continuous_id.matrix_det.tendsto U1Bar).comp hU1_tendsto
  have hadj_tendsto : ∀ a i', Filter.Tendsto (fun m => (U1 A (seq (idx m)).1).adjugate a i')
      Filter.atTop (nhds (U1Bar.adjugate a i')) := by
    intro a i'
    have hcont : Continuous (fun M : Matrix (Fin r) (Fin r) ℝ => M.adjugate a i') := by
      have hform : (fun M : Matrix (Fin r) (Fin r) ℝ => M.adjugate a i') =
          fun M => (M.updateRow i' (Pi.single a 1)).det := by
        ext M; rw [Matrix.adjugate_apply]
      rw [hform]
      apply Continuous.matrix_det
      apply continuous_pi; intro p
      apply continuous_pi; intro q
      by_cases hp : p = i'
      · subst hp; simp only [Matrix.updateRow_self]; exact continuous_const
      · simp only [Matrix.updateRow_ne hp]
        exact (continuous_apply q).comp (continuous_apply p)
    exact (hcont.tendsto U1Bar).comp hU1_tendsto
  have hV_tendsto : Filter.Tendsto (fun m => Vmat A (seq (idx m)).1 j i) Filter.atTop
      (nhds (Vmat A t.1 j i)) := by
    rw [← hW_eq]
    have hpt : ∀ m, Vmat A (seq (idx m)).1 j i =
        ∑ a : Fin r, topFrame A (seq (idx m)).1 a (.inr j) *
          ((U1 A (seq (idx m)).1).det⁻¹ * (U1 A (seq (idx m)).1).adjugate a i) := by
      intro m
      simp only [Vmat, Matrix.mul_apply, U2, Matrix.of_apply, Matrix.inv_def, Matrix.smul_apply,
        smul_eq_mul, Ring.inverse_eq_inv']
    have hlim_eq : (U2Bar * U1Bar⁻¹) j i =
        ∑ a : Fin r, uBar a (.inr j) * (U1Bar.det⁻¹ * U1Bar.adjugate a i) := by
      simp only [Matrix.mul_apply, U2Bar, Matrix.of_apply, Matrix.inv_def, Matrix.smul_apply,
        smul_eq_mul, Ring.inverse_eq_inv']
    simp_rw [hpt]
    rw [hlim_eq]
    refine tendsto_finsetSum _ fun a _ => ?_
    exact (hu_coord a (.inr j)).mul ((hdet_tendsto.inv₀ hdetBar).mul (hadj_tendsto a i))
  -- Contradicts hns_far!
  rw [Metric.tendsto_atTop] at hV_tendsto
  obtain ⟨M, hM⟩ := hV_tendsto ε hε
  have h1 := hM M le_rfl
  have h2 := hns_far (φ M)
  linarith

/-- Bai's Lemma 8 (connectedness): `Vmat A α j i ≤ 0` for all `α ∈ [0, 1]`. -/
lemma Vmat_nonpos {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (A : Fin r → Fin s → ℝ) (δ : ℝ)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) (hδr : δ ≤ r)
    (hgap : (r : ℝ) < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ ∨
            ((splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ = r ∧ δ < r)) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin s, ∀ i : Fin r, Vmat A α j i ≤ 0 := by
  let S : Set ℝ := Set.Ico (0 : ℝ) 1
  let Γ : Set ℝ := {α ∈ S | ∀ j i, Vmat A α j i ≤ 0}
  have h0_mem : (0 : ℝ) ∈ Γ := by
    refine ⟨⟨le_rfl, by norm_num⟩, fun j i => ?_⟩
    rw [Vmat_zero hr hs A δ hδ hδr hgap]
    simp only [Matrix.of_apply]
    have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < 1 / (s : ℝ) := one_div_pos.mpr hs0
    linarith
  -- Key strict negativity on Γ via Vmat_quad_eq
  have hstrict_on_Γ : ∀ α ∈ Γ, ∀ j i, Vmat A α j i < 0 := by
    intro α ⟨⟨hα0, hα1⟩, hle⟩ j i
    have hq := Vmat_quad_eq hr hs A δ α hδ hδr hgap ⟨hα0, le_of_lt hα1⟩ j i
    have hden_pos : 0 < (1 - α) * (s : ℝ) + α * ((r : ℝ) + ∑ j' : Fin s, A i j') := by
      have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
      have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      have hd0 : 0 ≤ ∑ j' : Fin s, A i j' := Finset.sum_nonneg fun j' _ => hA0 i j'
      nlinarith
    have hf0 : 0 ≤ ∑ i' : Fin r, A i' j := Finset.sum_nonneg fun i' _ => hA0 i' j
    have ht1 : -(1 - α) < 0 := by linarith
    have ht2 : -α * A i j ≤ 0 := by nlinarith [hA0 i j]
    have ht3 : α * (∑ i' : Fin r, A i' j) * Vmat A α j i ≤ 0 := by
      have h1 : 0 ≤ α * ∑ i' : Fin r, A i' j := mul_nonneg hα0 hf0
      exact mul_nonpos_of_nonneg_of_nonpos h1 (hle j i)
    have ht4 : 0 ≤ ∑ i' : Fin r, ∑ j' : Fin s, (1 - A i' j') * Vmat A α j i' * Vmat A α j' i := by
      apply Finset.sum_nonneg; intro i' _
      apply Finset.sum_nonneg; intro j' _
      have h1 : 0 ≤ 1 - A i' j' := by linarith [hA1 i' j']
      have h2 : 0 ≤ Vmat A α j i' * Vmat A α j' i := mul_nonneg_of_nonpos_of_nonpos (hle j i') (hle j' i)
      nlinarith
    have hprod_neg : ((1 - α) * (s : ℝ) + α * ((r : ℝ) + ∑ j' : Fin s, A i j')) * Vmat A α j i < 0 := by
      nlinarith
    by_contra hge
    push Not at hge
    have : 0 ≤ ((1 - α) * (s : ℝ) + α * ((r : ℝ) + ∑ j' : Fin s, A i j')) * Vmat A α j i :=
      mul_nonneg (le_of_lt hden_pos) hge
    linarith
  -- Show S ⊆ Γ using connectedness of Ico 0 1
  have hS_sub : S ⊆ Γ := by
    let U : Set ℝ := {α | ∀ j i, Vmat A α j i < 0}
    let W : Set ℝ := {α | ∃ j i, 0 < Vmat A α j i}
    -- Actually work in the subtype S = Ico 0 1, or use isPreconnected_Ico directly via U1 and U2 open in ℝ!
    have hcont : ∀ j i, ContinuousOn (fun α => Vmat A α j i) S := fun j i =>
      (Vmat_continuousOn hr hs A δ hδ hδr hgap j i).mono Set.Ico_subset_Icc_self
    -- For every α ∈ S, either α ∈ Γ (hence ∀ j i, V < 0, open nbhd in Γ) or ∃ j i, V > 0 (open nbhd in S \ Γ)!
    have hopen_in_S : ∀ α ∈ Γ, ∃ δ0 > 0, ∀ β ∈ S, |β - α| < δ0 → β ∈ Γ := by
      intro α hα
      have hper : ∀ p : Fin s × Fin r, ∃ δp > 0, ∀ β ∈ S, |β - α| < δp → Vmat A β p.1 p.2 ≤ 0 := by
        intro p
        have hneg : Vmat A α p.1 p.2 < 0 := hstrict_on_Γ α hα p.1 p.2
        have hca := Metric.continuousOn_iff.mp (hcont p.1 p.2) α hα.1 (-Vmat A α p.1 p.2) (by linarith)
        obtain ⟨δp, hδp, hball⟩ := hca
        refine ⟨δp, hδp, fun β hβ hdist => ?_⟩
        have hb := hball β hβ (by simpa [Real.dist_eq] using hdist)
        rw [Real.dist_eq, abs_lt] at hb
        linarith
      choose δf hδf_pos hδf_le using hper
      have hne_univ : (Finset.univ : Finset (Fin s × Fin r)).Nonempty :=
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
      let δ0 := (Finset.univ : Finset (Fin s × Fin r)).inf' hne_univ δf
      have hδ0_pos : 0 < δ0 := by
        obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' hne_univ δf
        dsimp [δ0]; rw [hp]; exact hδf_pos p
      refine ⟨δ0, hδ0_pos, fun β hβ hdist => ⟨hβ, fun j i => ?_⟩⟩
      apply hδf_le (j, i) β hβ
      exact lt_of_lt_of_le hdist (Finset.inf'_le δf (Finset.mem_univ (j, i)))
    have hopen_compl : ∀ α ∈ S \ Γ, ∃ δ0 > 0, ∀ β ∈ S, |β - α| < δ0 → β ∈ S \ Γ := by
      intro α ⟨hαS, hαnot⟩
      have hex : ∃ j i, 0 < Vmat A α j i := by
        by_contra h
        push Not at h
        exact hαnot ⟨hαS, h⟩
      obtain ⟨j, i, hpos⟩ := hex
      have hca := Metric.continuousOn_iff.mp (hcont j i) α hαS (Vmat A α j i) hpos
      obtain ⟨δ0, hδ0, hball⟩ := hca
      refine ⟨δ0, hδ0, fun β hβ hdist => ⟨hβ, fun hβΓ => ?_⟩⟩
      have hb := hball β hβ (by simpa [Real.dist_eq] using hdist)
      rw [Real.dist_eq, abs_lt] at hb
      have := hβΓ.2 j i
      linarith
    -- Use IsPreconnected on S = Ico 0 1 with open sets G1, G2 in ℝ!
    let G1 : Set ℝ := ⋃ α ∈ Γ, Metric.ball α (Classical.choose (hopen_in_S α ‹_›))
    -- Even cleaner: directly use sup of {t ∈ [0, 1] | Ico 0 t ⊆ Γ}!
    by_contra hnot
    obtain ⟨β0, hβ0S, hβ0not⟩ := Set.not_subset.mp hnot
    let T : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ x, 0 ≤ x → x ≤ t → x < 1 → x ∈ Γ}
    have hT_ne : T.Nonempty := ⟨0, ⟨le_rfl, by norm_num⟩, fun x hx0 hxle _ => by
      have : x = 0 := le_antisymm hxle hx0; subst this; exact h0_mem⟩
    have hT_bdd : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
    let c := sSup T
    have hc0 : 0 ≤ c := le_csSup hT_bdd hT_ne.some_mem |>.trans' (by linarith [hT_ne.some_mem.1.1])
    have hc_le : c ≤ β0 := by
      apply csSup_le hT_ne
      intro t ht
      by_contra hgt
      push Not at hgt
      exact hβ0not (ht.2 β0 hβ0S.1 (le_of_lt hgt) hβ0S.2)
    have hcS : c ∈ S := ⟨hc0, lt_of_le_of_lt hc_le hβ0S.2⟩
    by_cases hcΓ : c ∈ Γ
    · obtain ⟨δ0, hδ0, hnbhd⟩ := hopen_in_S c hcΓ
      let c' := min (c + δ0 / 2) 1
      have hc'T : c' ∈ T := by
        refine ⟨⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩, ?_⟩
        intro x hx0 hxc' hx1
        by_cases hxc : x < c
        · obtain ⟨t, htT, hxt⟩ := exists_lt_of_lt_csSup hT_ne hxc
          exact htT.2 x hx0 (le_of_lt hxt) hx1
        · apply hnbhd x ⟨hx0, hx1⟩
          rw [abs_lt]
          constructor <;> linarith [min_le_left (c + δ0 / 2) 1]
      have hle_c : c' ≤ c := le_csSup hT_bdd hc'T
      have hlt_c : c < c' := lt_min (by linarith) hcS.2
      linarith
    · obtain ⟨δ0, hδ0, hnbhd⟩ := hopen_compl c ⟨hcS, hcΓ⟩
      by_cases hc_eq0 : c = 0
      · rw [hc_eq0] at hcΓ; exact hcΓ h0_mem
      · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq0)
        obtain ⟨t, htT, htc⟩ := exists_lt_of_lt_csSup hT_ne (show max 0 (c - δ0 / 2) < c by
          exact max_lt hc_pos (by linarith))
        have ht_le_c : t ≤ c := le_csSup hT_bdd htT
        have htS : t ∈ S := ⟨le_trans (le_max_left _ _) (le_of_lt htc), lt_of_le_of_lt ht_le_c hcS.2⟩
        have ht_in : t ∈ Γ := htT.2 t htS.1 le_rfl htS.2
        have ht_out : t ∈ S \ Γ := hnbhd t htS (by
          rw [abs_lt]; constructor <;> linarith [le_max_right (0 : ℝ) (c - δ0 / 2)])
        exact ht_out.2 ht_in
  -- Finally extend from [0, 1) to [0, 1] by continuity at 1
  intro α hα j i
  by_cases h1 : α = 1
  · subst h1
    have hcont := Vmat_continuousOn hr hs A δ hδ hδr hgap j i
    have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have hmem : ∀ n : ℕ, (1 : ℝ) - 1 / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
      have hgt0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hpos
      constructor <;> linarith
    have hVseq : Filter.Tendsto (fun n : ℕ => Vmat A ((1 : ℝ) - 1 / ((n : ℝ) + 2)) j i)
        Filter.atTop (nhds (Vmat A 1 j i)) := by
      have hcw := hcont.continuousWithinAt (show (1 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      exact hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
        (Filter.Eventually.of_forall hmem))
    have hle_seq : ∀ n : ℕ, Vmat A ((1 : ℝ) - 1 / ((n : ℝ) + 2)) j i ≤ 0 := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hgt0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hpos
      have hmemS : (1 : ℝ) - 1 / ((n : ℝ) + 2) ∈ S := ⟨(hmem n).1, by linarith⟩
      exact (hS_sub hmemS).2 j i
    exact le_of_tendsto hVseq (Filter.Eventually.of_forall hle_seq)
  · exact (hS_sub ⟨hα.1, lt_of_le_of_ne hα.2 h1⟩).2 j i

/-- Bai's Key Lemma (Lemma 5): under `λ_{r-1}(L_1) > r` or `λ_{r-1}(L_1) = r > δ`,
    `∑_{a < r} λ_a(L_1) ≤ r^2 + ∑_{i, j} A i j`. -/
lemma bai_key_lemma {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (A : Fin r → Fin s → ℝ) (δ : ℝ)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (hδ : ∀ j : Fin s, ∑ i : Fin r, A i j ≤ δ) (hδr : δ ≤ r)
    (hgap : (r : ℝ) < (splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ ∨
            ((splitLap_isHermitian A).eigenvalues₀ ⟨r - 1, by simp; omega⟩ = r ∧ δ < r)) :
    ∑ a : Fin r, (splitLap_isHermitian A).eigenvalues₀ ⟨a.val, by simp; omega⟩ ≤
      (r : ℝ) ^ 2 + ∑ i : Fin r, ∑ j : Fin s, A i j := by
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hV_np := Vmat_nonpos hr hs A δ hA0 hA1 hδ hδr hgap 1 h1mem
  -- Similarity Xmat A 1 * U1 A 1 = U1 A 1 * diag(λ_0, ..., λ_{r-1})
  let hL1α := Lα_isHermitian A 1
  let D : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal fun a : Fin r => hL1α.eigenvalues₀ ⟨a.val, by simp; omega⟩
  have hsim : Xmat A 1 * U1 A 1 = U1 A 1 * D := by
    -- Column `a` of (U1; U2) is topFrame A 1 a = ∑ i, U1 i a • Bcol (Vmat A 1) i
    have hframe_eq : ∀ a : Fin r, topFrame A 1 a = ∑ i : Fin r, (U1 A 1 i a) • Bcol (Vmat A 1) i := by
      intro a
      have hunit : IsUnit (U1 A 1).det := isUnit_iff_ne_zero.mpr (U1_det_ne_zero hr hs A δ 1 hδ hδr hgap h1mem)
      have hmul : (U1 A 1)⁻¹ * U1 A 1 = 1 := Matrix.nonsing_inv_mul (U1 A 1) hunit
      ext x
      cases x with
      | inl i' =>
        simp [Bcol, U1]
      | inr j =>
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Bcol, Vmat]
        have h1 : (U2 A 1 * (U1 A 1)⁻¹ * U1 A 1) j a = U2 A 1 j a := by
          rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
        change U2 A 1 j a = ∑ i : Fin r, U1 A 1 i a * (U2 A 1 * (U1 A 1)⁻¹) j i
        rw [← h1]
        simp only [Matrix.mul_apply]
        apply Finset.sum_congr rfl; intro i _; ring
    ext i' a
    have h1 := congrFun (mulVec_eigVec₀ hL1α ⟨a.val, by simp; omega⟩) (.inl i')
    rw [show eigVec₀ hL1α ⟨a.val, by simp; omega⟩ = topFrame A 1 a from rfl] at h1
    have h2 : ((Lα A 1).mulVec (topFrame A 1 a)) (.inl i') = (Xmat A 1 * U1 A 1) i' a := by
      conv_lhs => rw [hframe_eq a]
      rw [Matrix.mulVec_sum]
      simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hcol : ∀ i : Fin r, ((Lα A 1).mulVec (Bcol (Vmat A 1) i)) (.inl i') = Xmat A 1 i' i := by
        intro i
        rw [Lα_mulVec_Bcol hr hs A δ 1 hδ hδr hgap h1mem i]
        simp [Bcol]
      simp_rw [hcol]
      simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro i _; ring
    have h3 : (hL1α.eigenvalues₀ ⟨a.val, by simp; omega⟩ • topFrame A 1 a) (.inl i') =
        (U1 A 1 * D) i' a := by
      simp [D, U1, Matrix.mul_diagonal, mul_comm]
    linarith
  have hunit : IsUnit (U1 A 1).det := isUnit_iff_ne_zero.mpr (U1_det_ne_zero hr hs A δ 1 hδ hδr hgap h1mem)
  have htr : (Xmat A 1).trace = ∑ a : Fin r, hL1α.eigenvalues₀ ⟨a.val, by simp; omega⟩ := by
    have hX : Xmat A 1 = U1 A 1 * D * (U1 A 1)⁻¹ := by
      calc Xmat A 1 = Xmat A 1 * (U1 A 1 * (U1 A 1)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
        _ = (Xmat A 1 * U1 A 1) * (U1 A 1)⁻¹ := by rw [Matrix.mul_assoc]
        _ = U1 A 1 * D * (U1 A 1)⁻¹ := by rw [hsim]
    rw [hX, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
    simp [Matrix.trace, D]
  have hL1eq : ∀ a : Fin r, hL1α.eigenvalues₀ ⟨a.val, by simp; omega⟩ =
      (splitLap_isHermitian A).eigenvalues₀ ⟨a.val, by simp; omega⟩ := by
    intro a
    have : Lα A 1 = splitLap A := by simp [Lα]
    congr 1
  simp_rw [← hL1eq, ← htr]
  -- Now bound trace (Xmat A 1) directly using Vmat A 1 ≤ 0 and 1 - A ≥ 0!
  simp only [Matrix.trace, Matrix.diag, Xmat, Matrix.of_apply, ↓reduceIte, sub_self, zero_mul,
    add_zero, one_mul]
  calc ∑ i : Fin r, ((r : ℝ) + ∑ j : Fin s, A i j + ∑ j' : Fin s, (1 - A i j') * Vmat A 1 j' i)
      ≤ ∑ i : Fin r, ((r : ℝ) + ∑ j : Fin s, A i j) := by
        apply Finset.sum_le_sum; intro i _
        have hnp : ∑ j' : Fin s, (1 - A i j') * Vmat A 1 j' i ≤ 0 :=
          Finset.sum_nonpos fun j' _ => mul_nonpos_of_nonneg_of_nonpos (by linarith [hA1 i j']) (hV_np j' i)
        linarith
    _ = (r : ℝ) ^ 2 + ∑ i : Fin r, ∑ j : Fin s, A i j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]

/-- Trace of `splitLap A` equals `r * (r - 1) + 2 * ∑_{i, j} A i j`. -/
lemma splitLap_trace {r s : ℕ} (A : Fin r → Fin s → ℝ) :
    (splitLap A).trace = (r : ℝ) * ((r : ℝ) - 1) + 2 * ∑ i : Fin r, ∑ j : Fin s, A i j := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, splitLap, Matrix.of_apply, ↓reduceIte,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hswap : ∑ j : Fin s, ∑ i : Fin r, A i j = ∑ i : Fin r, ∑ j : Fin s, A i j := Finset.sum_comm
  linarith

/-- Sum of `eigenvalues₀` of a real Hermitian matrix equals its trace. -/
lemma sum_eigenvalues₀_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    ∑ k : Fin (Fintype.card ι), hM.eigenvalues₀ k = M.trace := by
  have htr : M.trace = ∑ x : ι, hM.eigenvalues x := by
    simpa using hM.trace_eq_sum_eigenvalues
  rw [htr]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  exact Fintype.sum_equiv e (fun k => hM.eigenvalues₀ k) (fun x => hM.eigenvalues x)
    (fun k => by simp [Matrix.IsHermitian.eigenvalues, e])

/-- Main Split-Graph Spectral Bound (Bai 2011 + complement + domination induction):
    for EVERY `{0, 1}`-split graph on `Fin r ⊕ Fin s` (`r ≥ 1`),
    `∑_k max (λ_k(L_H) - r) 0 ≤ ∑_{i, j} A i j`. -/
lemma split_graph_pos_eig_sum_le :
    ∀ (s r : ℕ) (_hr : 1 ≤ r) (A : Fin r → Fin s → ℝ)
      (_hA : ∀ i j, A i j = 0 ∨ A i j = 1),
      ∑ k : Fin (Fintype.card (Fin r ⊕ Fin s)),
        max ((splitLap_isHermitian A).eigenvalues₀ k - (r : ℝ)) 0 ≤
          ∑ i : Fin r, ∑ j : Fin s, A i j := by
  intro s
  induction s with
  | zero =>
    intro r _hr A _hA
    have hle : ∀ k : Fin (Fintype.card (Fin r ⊕ Fin 0)),
        (splitLap_isHermitian A).eigenvalues₀ k ≤ (r : ℝ) := by
      intro k
      let hM := splitLap_isHermitian A
      let v := eigVec₀ hM k
      have hv_norm : dotProduct v v = 1 := by rw [dotProduct_eigVec₀, if_pos rfl]
      have hq : dotProduct v ((splitLap A).mulVec v) = hM.eigenvalues₀ k := by
        rw [mulVec_eigVec₀, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
      rw [← hq, splitLap_quad]
      have hs0 : ∑ i : Fin r, ∑ j : Fin 0, A i j * (v (.inl i) - v (.inr j)) ^ 2 = 0 := by simp
      rw [hs0, add_zero]
      have hK : (∑ i : Fin r, ∑ i' : Fin r, (v (.inl i) - v (.inl i')) ^ 2) / 2 =
          (r : ℝ) * (∑ i : Fin r, v (.inl i) ^ 2) - (∑ i : Fin r, v (.inl i)) ^ 2 := by
        have hexp : ∀ i i' : Fin r, (v (.inl i) - v (.inl i')) ^ 2 =
            v (.inl i) ^ 2 - 2 * v (.inl i) * v (.inl i') + v (.inl i') ^ 2 := fun _ _ => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have s1 : ∑ i : Fin r, ∑ _i' : Fin r, v (.inl i) ^ 2 = (r : ℝ) * ∑ i : Fin r, v (.inl i) ^ 2 := by
          simp [Finset.mul_sum]
        have s2 : ∑ i : Fin r, ∑ i' : Fin r, 2 * v (.inl i) * v (.inl i') = 2 * (∑ i : Fin r, v (.inl i)) ^ 2 := by
          have : ∀ i, ∑ i' : Fin r, 2 * v (.inl i) * v (.inl i') =
              2 * v (.inl i) * ∑ i' : Fin r, v (.inl i') := fun i => by rw [Finset.mul_sum]
          simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum]; ring
        have s3 : ∑ _i : Fin r, ∑ i' : Fin r, v (.inl i') ^ 2 = (r : ℝ) * ∑ i : Fin r, v (.inl i) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
        linarith
      have hdot : ∑ i : Fin r, v (.inl i) ^ 2 = 1 := by
        simpa [dotProduct, Fintype.sum_sum_type, sq] using hv_norm
      rw [hK, hdot]
      nlinarith [sq_nonneg (∑ i : Fin r, v (.inl i))]
    have h0 : ∑ k : Fin (Fintype.card (Fin r ⊕ Fin 0)),
        max ((splitLap_isHermitian A).eigenvalues₀ k - (r : ℝ)) 0 = 0 := by
      apply Finset.sum_eq_zero; intro k _
      exact max_eq_right (by linarith [hle k])
    rw [h0]; simp
  | succ s ih =>
    intro r hr A hA
    have hA0 : ∀ i j, 0 ≤ A i j := fun i j => by rcases hA i j with h | h <;> linarith
    have hA1 : ∀ i j, A i j ≤ 1 := fun i j => by rcases hA i j with h | h <;> linarith
    let hL1 := splitLap_isHermitian A
    have hne_s : (Finset.univ : Finset (Fin (s + 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let δ : ℝ := (Finset.univ : Finset (Fin (s + 1))).sup' hne_s (fun j => ∑ i : Fin r, A i j)
    have hδ : ∀ j : Fin (s + 1), ∑ i : Fin r, A i j ≤ δ := fun j =>
      Finset.le_sup' (f := fun j => ∑ i : Fin r, A i j) (Finset.mem_univ j)
    have hδr : δ ≤ (r : ℝ) := by
      dsimp [δ]
      rw [Finset.sup'_le_iff]
      intro j _
      calc ∑ i : Fin r, A i j ≤ ∑ _i : Fin r, (1 : ℝ) := Finset.sum_le_sum fun i _ => hA1 i j
        _ = (r : ℝ) := by simp
    -- Eigenvalue at index r is ≤ δ ≤ r
    have heig_r_le : hL1.eigenvalues₀ ⟨r, by simp⟩ ≤ (r : ℝ) := by
      have h1 := Lα_eig_r_le (r := r) (s := s + 1) (by omega) A 1 δ (by norm_num) le_rfl hδ
      have hL1eq : (Lα_isHermitian A 1).eigenvalues₀ ⟨r, by simp⟩ =
          hL1.eigenvalues₀ ⟨r, by simp⟩ := by
        have : Lα A 1 = splitLap A := by simp [Lα]
        congr 1
      linarith
    have htail0 : ∀ k : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))), r ≤ k.val →
        max (hL1.eigenvalues₀ k - (r : ℝ)) 0 = 0 := by
      intro k hk
      have hle := le_trans (hL1.eigenvalues₀_antitone (by exact hk)) heig_r_le
      exact max_eq_right (by linarith)
    -- Split sum into k < r (tail is 0)
    have hsum_top_r : ∑ k : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))),
        max (hL1.eigenvalues₀ k - (r : ℝ)) 0 =
        ∑ a : Fin r, max (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - (r : ℝ)) 0 := by
      let f : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))) → ℝ := fun k => max (hL1.eigenvalues₀ k - (r : ℝ)) 0
      have h1 : ∑ k : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))), f k =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))) => k.val < r), f k := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k.val < r)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))) => ¬ k.val < r), f k = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          exact htail0 k (Nat.le_of_not_lt (Finset.mem_filter.mp hk).2)
        linarith
      rw [h1]
      refine (Finset.sum_bij (fun (a : Fin r) _ => (⟨a.val, by simp; omega⟩ : Fin (Fintype.card (Fin r ⊕ Fin (s + 1)))))
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (Fin.mk.inj h))
        (fun k hk => ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)).symm
    -- Now case split on λ_{r-1} vs r
    rcases lt_trichotomy (r : ℝ) (hL1.eigenvalues₀ ⟨r - 1, by simp; omega⟩) with hgt | heq | hlt
    · -- Case 1: r < λ_{r-1}
      have hbai := bai_key_lemma hr (by omega) A δ hA0 hA1 hδ hδr (Or.inl hgt)
      rw [hsum_top_r]
      have hmax : ∀ a : Fin r, max (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - (r : ℝ)) 0 =
          hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - (r : ℝ) := by
        intro a
        have hge : (r : ℝ) ≤ hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ :=
          le_trans (le_of_lt hgt) (hL1.eigenvalues₀_antitone (by change a.val ≤ r - 1; omega))
        exact max_eq_left (by linarith)
      simp_rw [hmax, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith
    · -- Case 2/3: λ_{r-1} = r
      by_cases hδlt : δ < (r : ℝ)
      · -- Case 2: λ_{r-1} = r > δ
        have hbai := bai_key_lemma hr (by omega) A δ hA0 hA1 hδ hδr (Or.inr ⟨heq.symm, hδlt⟩)
        rw [hsum_top_r]
        have hmax : ∀ a : Fin r, max (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - (r : ℝ)) 0 =
            hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - (r : ℝ) := by
          intro a
          have hge : (r : ℝ) ≤ hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ :=
            le_trans (le_of_eq heq) (hL1.eigenvalues₀_antitone (by change a.val ≤ r - 1; omega))
          exact max_eq_left (by linarith)
        simp_rw [hmax, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith
      · -- Case 3: λ_{r-1} = r and δ = r — move a dominating vertex j0 ∈ S into clique K!
        have hδeq : δ = (r : ℝ) := le_antisymm hδr (le_of_not_gt hδlt)
        obtain ⟨j0, _, hj0_eq⟩ := Finset.exists_mem_eq_sup' hne_s (fun j => ∑ i : Fin r, A i j)
        have hj0_sum : ∑ i : Fin r, A i j0 = (r : ℝ) := by rw [← hj0_eq]; exact hδeq
        have hj0_all : ∀ i : Fin r, A i j0 = 1 := by
          intro i
          by_contra hne1
          have hlt1 : A i j0 < 1 := lt_of_le_of_ne (hA1 i j0) hne1
          have hlt_sum : ∑ i' : Fin r, A i' j0 < ∑ _i' : Fin r, (1 : ℝ) :=
            Finset.sum_lt_sum (fun i' _ => hA1 i' j0) ⟨i, Finset.mem_univ i, hlt1⟩
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt_sum
          linarith
        -- Equivalence e : (Fin r ⊕ Fin (s + 1)) ≃ (Fin (r + 1) ⊕ Fin s) moving j0 into clique
        let σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap j0 (Fin.last s)
        have hσ_j0 : σ j0 = Fin.last s := Equiv.swap_apply_left j0 (Fin.last s)
        have hσ_last : σ (Fin.last s) = j0 := Equiv.swap_apply_right j0 (Fin.last s)
        let e : (Fin r ⊕ Fin (s + 1)) ≃ (Fin (r + 1) ⊕ Fin s) :=
          { toFun := fun x => match x with
              | .inl i => .inl i.castSucc
              | .inr j => if h : (σ j).val < s then .inr ⟨(σ j).val, h⟩ else .inl (Fin.last r)
            invFun := fun y => match y with
              | .inl i => if h : i.val < r then .inl ⟨i.val, h⟩ else .inr j0
              | .inr j => .inr (σ j.castSucc)
            left_inv := fun x => by
              cases x with
              | inl i => simp [Fin.castSucc]
              | inr j =>
                dsimp
                by_cases h : (σ j).val < s
                · rw [dif_pos h]
                  have hcs : (⟨(σ j).val, h⟩ : Fin s).castSucc = σ j := Fin.ext rfl
                  simp [hcs, σ]
                · rw [dif_neg h]
                  have hlast : σ j = Fin.last s := Fin.ext (by
                    have := (σ j).isLt; dsimp [Fin.last]; omega)
                  have hj : j = j0 := by
                    have := congrArg σ hlast
                    simpa [σ, hσ_last] using this
                  subst hj; simp
            right_inv := fun y => by
              cases y with
              | inl i =>
                dsimp
                by_cases h : i.val < r
                · rw [dif_pos h]; simp
                · rw [dif_neg h]
                  have hil : i = Fin.last r := Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega)
                  subst hil
                  simp [hσ_j0]
              | inr j =>
                dsimp
                have hσ2 : σ (σ j.castSucc) = j.castSucc := Equiv.swap_apply_self _ _ _
                rw [hσ2]; simp [j.isLt] }
        let A' : Fin (r + 1) → Fin s → ℝ := fun i' j' =>
          if h : i'.val < r then A ⟨i'.val, h⟩ (σ j'.castSucc) else 0
        have hA' : ∀ i' j', A' i' j' = 0 ∨ A' i' j' = 1 := by
          intro i' j'; dsimp [A']
          split_ifs with h
          · exact hA ⟨i'.val, h⟩ (σ j'.castSucc)
          · exact Or.inl rfl
        have hA'_sum : ∑ i' : Fin (r + 1), ∑ j' : Fin s, A' i' j' =
            (∑ i : Fin r, ∑ j : Fin (s + 1), A i j) - (r : ℝ) := by
          rw [Fin.sum_univ_castSucc]
          have hlast0 : ∑ j' : Fin s, A' (Fin.last r) j' = 0 := by
            apply Finset.sum_eq_zero; intro j' _; simp [A']
          rw [hlast0, add_zero]
          have hper : ∀ i : Fin r, ∑ j' : Fin s, A' i.castSucc j' =
              (∑ j : Fin (s + 1), A i j) - 1 := by
            intro i
            have h1 : ∀ j' : Fin s, A' i.castSucc j' = A i (σ j'.castSucc) := fun j' => by
              simp [A', i.isLt]
            simp_rw [h1]
            have h2 : ∑ j : Fin (s + 1), A i j = ∑ j : Fin (s + 1), A i (σ j) :=
              (Equiv.sum_comp σ (fun j => A i j)).symm
            rw [h2, Fin.sum_univ_castSucc, hσ_last, hj0_all i]
            ring
          simp_rw [hper, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
        -- Show splitLap A' = Matrix.reindex e e (splitLap A)
        have hmat_eq : splitLap A' = Matrix.reindex e e (splitLap A) := by
          have hrow_sum : ∀ i : Fin r, ∑ j' : Fin s, A' i.castSucc j' = (∑ j : Fin (s + 1), A i j) - 1 := by
            intro i
            have h1 : ∀ j' : Fin s, A' i.castSucc j' = A i (σ j'.castSucc) := fun j' => by
              simp [A', i.isLt]
            simp_rw [h1]
            have h2 : ∑ j : Fin (s + 1), A i j = ∑ j : Fin (s + 1), A i (σ j) :=
              (Equiv.sum_comp σ (fun j => A i j)).symm
            rw [h2, Fin.sum_univ_castSucc, hσ_last, hj0_all i]; ring
          have hcol_sum : ∀ j' : Fin s, ∑ i' : Fin (r + 1), A' i' j' = ∑ i : Fin r, A i (σ j'.castSucc) := by
            intro j'
            rw [Fin.sum_univ_castSucc]
            have hlast : A' (Fin.last r) j' = 0 := by simp [A']
            rw [hlast, add_zero]
            apply Finset.sum_congr rfl; intro i _; simp [A', i.isLt]
          ext y₁ y₂
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
          cases y₁ with
          | inl i₁ =>
            cases y₂ with
            | inl i₂ =>
              by_cases h1 : i₁.val < r <;> by_cases h2 : i₂.val < r
              · have he1 : e.symm (.inl i₁) = .inl ⟨i₁.val, h1⟩ := by simp [e, h1]
                have he2 : e.symm (.inl i₂) = .inl ⟨i₂.val, h2⟩ := by simp [e, h2]
                rw [he1, he2]
                by_cases heq : i₁ = i₂
                · subst heq
                  have hi : i₁ = (⟨i₁.val, h1⟩ : Fin r).castSucc := Fin.ext rfl
                  simp only [splitLap, Matrix.of_apply, ↓reduceIte]
                  have hsum_i := hrow_sum ⟨i₁.val, h1⟩
                  rw [← hi] at hsum_i
                  rw [hsum_i]; push_cast; ring
                · have hne : (⟨i₁.val, h1⟩ : Fin r) ≠ ⟨i₂.val, h2⟩ := fun h => heq (Fin.ext (Fin.mk.inj h))
                  simp [splitLap, heq, hne]
              · have he1 : e.symm (.inl i₁) = .inl ⟨i₁.val, h1⟩ := by simp [e, h1]
                have he2 : e.symm (.inl i₂) = .inr j0 := by simp [e, h2]
                have hne : i₁ ≠ i₂ := fun h => h2 (h ▸ h1)
                rw [he1, he2]; simp [splitLap, hne, hj0_all]
              · have he1 : e.symm (.inl i₁) = .inr j0 := by simp [e, h1]
                have he2 : e.symm (.inl i₂) = .inl ⟨i₂.val, h2⟩ := by simp [e, h2]
                have hne : i₁ ≠ i₂ := fun h => h1 (h.symm ▸ h2)
                rw [he1, he2]; simp [splitLap, hne, hj0_all]
              · have hi1 : i₁ = Fin.last r := Fin.ext (by have := i₁.isLt; dsimp [Fin.last]; omega)
                have hi2 : i₂ = Fin.last r := Fin.ext (by have := i₂.isLt; dsimp [Fin.last]; omega)
                subst hi1; subst hi2
                have he1 : e.symm (.inl (Fin.last r)) = .inr j0 := by simp [e]
                rw [he1]; simp only [splitLap, Matrix.of_apply, ↓reduceIte]
                have hzero : ∑ j' : Fin s, A' (Fin.last r) j' = 0 := by
                  apply Finset.sum_eq_zero; intro j' _; simp [A']
                rw [hzero, hj0_sum]; push_cast; ring
            | inr j₂ =>
              have he2 : e.symm (.inr j₂) = .inr (σ j₂.castSucc) := by simp [e]
              by_cases h1 : i₁.val < r
              · have he1 : e.symm (.inl i₁) = .inl ⟨i₁.val, h1⟩ := by simp [e, h1]
                rw [he1, he2]; simp [splitLap, A', h1]
              · have he1 : e.symm (.inl i₁) = .inr j0 := by simp [e, h1]
                have hne : j0 ≠ σ j₂.castSucc := by
                  intro h
                  have h2 := congrArg σ h
                  rw [hσ_j0, Equiv.swap_apply_self] at h2
                  have := congrArg Fin.val h2
                  dsimp [Fin.last, Fin.castSucc] at this; omega
                rw [he1, he2]; simp [splitLap, A', h1, hne]
          | inr j₁ =>
            have he1 : e.symm (.inr j₁) = .inr (σ j₁.castSucc) := by simp [e]
            cases y₂ with
            | inl i₂ =>
              by_cases h2 : i₂.val < r
              · have he2 : e.symm (.inl i₂) = .inl ⟨i₂.val, h2⟩ := by simp [e, h2]
                rw [he1, he2]; simp [splitLap, A', h2]
              · have he2 : e.symm (.inl i₂) = .inr j0 := by simp [e, h2]
                have hne : σ j₁.castSucc ≠ j0 := by
                  intro h
                  have h1 := congrArg σ h
                  rw [hσ_j0, Equiv.swap_apply_self] at h1
                  have := congrArg Fin.val h1
                  dsimp [Fin.last, Fin.castSucc] at this; omega
                rw [he1, he2]; simp [splitLap, A', h2, hne]
            | inr j₂ =>
              have he2 : e.symm (.inr j₂) = .inr (σ j₂.castSucc) := by simp [e]
              rw [he1, he2]
              by_cases heq : j₁ = j₂
              · subst heq; simp only [splitLap, Matrix.of_apply, ↓reduceIte, hcol_sum]
              · have hne : σ j₁.castSucc ≠ σ j₂.castSucc :=
                  fun h => heq (Fin.castSucc_injective s (σ.injective h))
                simp [splitLap, heq, hne]
        -- Apply induction hypothesis to A' and transport eigenvalues back via e
        have hih := ih (r + 1) (by omega) A' hA'
        rw [hA'_sum] at hih
        have heig_eq : ∀ k : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))),
            (splitLap_isHermitian A').eigenvalues₀ (Fin.cast (Fintype.card_congr e) k) =
              hL1.eigenvalues₀ k := by
          intro k
          have hB : (Matrix.reindex e e (splitLap A)).IsHermitian := hmat_eq ▸ splitLap_isHermitian A'
          have h1 := eigenvalues₀_reindex hL1 e hB k
          have h2 : (splitLap_isHermitian A').eigenvalues₀ (Fin.cast (Fintype.card_congr e) k) =
              hB.eigenvalues₀ (Fin.cast (Fintype.card_congr e) k) := by
            congr 1
          exact h2.trans h1
        have hsum_r1 : ∑ a : Fin r, max (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - ((r + 1 : ℕ) : ℝ)) 0 ≤
            (∑ i : Fin r, ∑ j : Fin (s + 1), A i j) - (r : ℝ) := by
          calc ∑ a : Fin r, max (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - ((r + 1 : ℕ) : ℝ)) 0
              ≤ ∑ k : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))),
                  max (hL1.eigenvalues₀ k - ((r + 1 : ℕ) : ℝ)) 0 := by
                have hinj : Function.Injective (fun a : Fin r => (⟨a.val, by simp; omega⟩ : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))))) :=
                  fun a b h => Fin.ext (Fin.mk.inj h)
                rw [← Finset.sum_image (f := fun k => max (hL1.eigenvalues₀ k - ((r + 1 : ℕ) : ℝ)) 0)
                  (fun a _ b _ h => hinj h)]
                exact Finset.sum_le_univ_sum_of_nonneg fun k => le_max_right _ _
            _ = ∑ k : Fin (Fintype.card (Fin (r + 1) ⊕ Fin s)),
                  max ((splitLap_isHermitian A').eigenvalues₀ k - ((r + 1 : ℕ) : ℝ)) 0 := by
                refine Finset.sum_bij (fun k _ => Fin.cast (Fintype.card_congr e) k)
                  (fun _ _ => Finset.mem_univ _)
                  (fun k₁ _ k₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun k _ => ⟨Fin.cast (Fintype.card_congr e).symm k, Finset.mem_univ _, Fin.ext rfl⟩)
                  (fun k _ => by rw [heig_eq k])
            _ ≤ (∑ i : Fin r, ∑ j : Fin (s + 1), A i j) - (r : ℝ) := hih
        rw [hsum_top_r]
        have hstep : ∑ a : Fin r, max (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - (r : ℝ)) 0 ≤
            (∑ a : Fin r, max (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - ((r + 1 : ℕ) : ℝ)) 0) + (r : ℝ) := by
          have h1 : ∀ a : Fin r, max (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - (r : ℝ)) 0 ≤
              max (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - ((r + 1 : ℕ) : ℝ)) 0 + 1 := by
            intro a
            push_cast
            exact max_le (by linarith [le_max_left (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - ((r : ℝ) + 1)) 0])
              (by linarith [le_max_right (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - ((r : ℝ) + 1)) 0])
          calc ∑ a : Fin r, max (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - (r : ℝ)) 0
              ≤ ∑ a : Fin r, (max (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - ((r + 1 : ℕ) : ℝ)) 0 + 1) :=
                Finset.sum_le_sum fun a _ => h1 a
            _ = (∑ a : Fin r, max (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - ((r + 1 : ℕ) : ℝ)) 0) + (r : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
                simp
        linarith
    · -- Case 4: λ_{r-1} < r
      by_cases hr1 : r = 1
      · subst hr1
        have hall : ∀ k : Fin (Fintype.card (Fin 1 ⊕ Fin (s + 1))),
            max (hL1.eigenvalues₀ k - ((1 : ℕ) : ℝ)) 0 = 0 := by
          intro k
          have hle : hL1.eigenvalues₀ k ≤ hL1.eigenvalues₀ ⟨0, by simp⟩ :=
            hL1.eigenvalues₀_antitone (Nat.zero_le k.val)
          have hlt0 : hL1.eigenvalues₀ ⟨0, by simp⟩ < (1 : ℝ) := by simpa using hlt
          exact max_eq_right (by push_cast; linarith)
        simp_rw [hall]
        simp only [Finset.sum_const_zero]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hA0 i j
      · have hr2 : 2 ≤ r := by omega
        -- Pass to complement split graph on Fin (s + 1) ⊕ Fin r!
        let Ac : Fin (s + 1) → Fin r → ℝ := fun j i => 1 - A i j
        have hAc0 : ∀ j i, 0 ≤ Ac j i := fun j i => by dsimp [Ac]; linarith [hA1 i j]
        have hAc1 : ∀ j i, Ac j i ≤ 1 := fun j i => by dsimp [Ac]; linarith [hA0 i j]
        let ec : (Fin (s + 1) ⊕ Fin r) ≃ (Fin r ⊕ Fin (s + 1)) := Equiv.sumComm (Fin (s + 1)) (Fin r)
        let Lc : Matrix (Fin r ⊕ Fin (s + 1)) (Fin r ⊕ Fin (s + 1)) ℝ :=
          Matrix.reindex ec ec (splitLap Ac)
        have hLc_herm : Lc.IsHermitian := by
          ext x y
          simp only [Matrix.conjTranspose_apply, star_trivial, Lc, Matrix.reindex_apply, Matrix.submatrix_apply]
          have := congrFun (congrFun (splitLap_isHermitian Ac).eq (ec.symm y)) (ec.symm x)
          simpa using this.symm
        have hLc_psd : ∀ v : Fin r ⊕ Fin (s + 1) → ℝ, 0 ≤ dotProduct v (Lc.mulVec v) := by
          intro v
          let w : Fin (s + 1) ⊕ Fin r → ℝ := fun z => v (ec z)
          have hdot : dotProduct v (Lc.mulVec v) = dotProduct w ((splitLap Ac).mulVec w) := by
            simp only [dotProduct, Matrix.mulVec, Lc, Matrix.reindex_apply, Matrix.submatrix_apply, w]
            rw [← Fintype.sum_equiv ec (fun z => v (ec z) * ∑ z', splitLap Ac z z' * v (ec z'))
              (fun x => v x * ∑ y, splitLap Ac (ec.symm x) (ec.symm y) * v y) (fun z => by
                congr 1
                exact Fintype.sum_equiv ec (fun z' => splitLap Ac z z' * v (ec z'))
                  (fun y => splitLap Ac (ec.symm (ec z)) (ec.symm y) * v y)
                  (fun z' => by simp))]
          rw [hdot]
          exact splitLap_psd Ac hAc0 w
        have hsum_mat : splitLap A + Lc + Matrix.of (fun _ _ => (1 : ℝ)) =
            (Fintype.card (Fin r ⊕ Fin (s + 1)) : ℝ) • (1 : Matrix (Fin r ⊕ Fin (s + 1)) (Fin r ⊕ Fin (s + 1)) ℝ) := by
          ext x y
          simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.one_apply, Fintype.card_sum, Fintype.card_fin, Lc, Matrix.reindex_apply,
            Matrix.submatrix_apply, ec, Equiv.sumComm_symm, Equiv.sumComm_apply]
          cases x with
          | inl i =>
            cases y with
            | inl i' =>
              by_cases h : i = i'
              · subst h
                simp only [Sum.swap_inl, splitLap, Matrix.of_apply, ↓reduceIte, Ac,
                  Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_one]
                push_cast; ring
              · simp [Sum.swap_inl, splitLap, h]
            | inr j =>
              simp [Sum.swap_inl, Sum.swap_inr, splitLap, Ac]; ring
          | inr j =>
            cases y with
            | inl i =>
              simp [Sum.swap_inl, Sum.swap_inr, splitLap, Ac]; ring
            | inr j' =>
              by_cases h : j = j'
              · subst h
                simp only [Sum.swap_inr, splitLap, Matrix.of_apply, ↓reduceIte, Ac,
                  Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_one]
                push_cast; ring
              · simp [Sum.swap_inr, splitLap, h]
        have ⟨hlast0, hcomp⟩ := eigenvalues₀_complement_lap hL1 hLc_herm
          (splitLap_psd A hA0) hLc_psd (splitLap_mulVec_one A) hsum_mat (by simp; omega)
        have hAc_eigs : ∀ a : Fin (s + 1),
            (splitLap_isHermitian Ac).eigenvalues₀ ⟨a.val, by simp; omega⟩ =
              ((r : ℝ) + ((s + 1 : ℕ) : ℝ)) - hL1.eigenvalues₀ ⟨r + s - 1 - a.val, by simp; omega⟩ := by
          intro a
          have hre := eigenvalues₀_reindex (splitLap_isHermitian Ac) ec hLc_herm ⟨a.val, by simp; omega⟩
          have hc := hcomp (Fin.cast (Fintype.card_congr ec) ⟨a.val, by simp; omega⟩) (by simp; omega)
          have hidx : (⟨Fintype.card (Fin r ⊕ Fin (s + 1)) - 2 - (Fin.cast (Fintype.card_congr ec) ⟨a.val, by simp; omega⟩).val, by simp; omega⟩ :
              Fin (Fintype.card (Fin r ⊕ Fin (s + 1)))) = ⟨r + s - 1 - a.val, by simp; omega⟩ := by
            ext; simp; omega
          rw [hidx] at hc
          simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at hc
          push_cast at hc ⊢; linarith
        -- Apply bai_key_lemma to Ac (clique size s + 1, co-clique size r)!
        have hAc_gt : ((s + 1 : ℕ) : ℝ) < (splitLap_isHermitian Ac).eigenvalues₀ ⟨(s + 1) - 1, by simp; omega⟩ := by
          have h1 := hAc_eigs ⟨s, by omega⟩
          have hidx1 : (⟨(s + 1) - 1, by simp; omega⟩ : Fin (Fintype.card (Fin (s + 1) ⊕ Fin r))) = ⟨s, by simp; omega⟩ := by
            ext; simp
          have hidx2 : (⟨r + s - 1 - s, by simp; omega⟩ : Fin (Fintype.card (Fin r ⊕ Fin (s + 1)))) = ⟨r - 1, by simp; omega⟩ := by
            ext; simp; omega
          rw [hidx1, h1, hidx2]
          linarith
        have hAc_bai := bai_key_lemma (r := s + 1) (s := r) (by omega) (by omega) Ac ((s + 1 : ℕ) : ℝ)
          hAc0 hAc1 (fun i => by
            calc ∑ j : Fin (s + 1), Ac j i ≤ ∑ _j : Fin (s + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ => hAc1 j i
              _ = ((s + 1 : ℕ) : ℝ) := by simp) le_rfl (Or.inl hAc_gt)
        have hAc_sum : ∑ j : Fin (s + 1), ∑ i : Fin r, Ac j i =
            (r : ℝ) * ((s + 1 : ℕ) : ℝ) - ∑ i : Fin r, ∑ j : Fin (s + 1), A i j := by
          have h1 : ∑ j : Fin (s + 1), ∑ i : Fin r, Ac j i =
              ∑ j : Fin (s + 1), (((r : ℝ)) - ∑ i : Fin r, A i j) := by
            apply Finset.sum_congr rfl; intro j _
            simp only [Ac, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
          rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hswap : ∑ j : Fin (s + 1), ∑ i : Fin r, A i j = ∑ i : Fin r, ∑ j : Fin (s + 1), A i j :=
            Finset.sum_comm
          linarith
        -- Relate ∑_{k < r - 1} λ_k(L1) to trace(L1) and ∑_{a < s + 1} λ_a(Ac)
        have htr_all : ∑ k : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))), hL1.eigenvalues₀ k =
            (r : ℝ) * ((r : ℝ) - 1) + 2 * ∑ i : Fin r, ∑ j : Fin (s + 1), A i j := by
          rw [sum_eigenvalues₀_eq_trace hL1, splitLap_trace]
        have hsum_split : ∑ k : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))), hL1.eigenvalues₀ k =
            (∑ a : Fin (r - 1), hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩) +
            (∑ b : Fin (s + 1), hL1.eigenvalues₀ ⟨r + s - 1 - b.val, by simp; omega⟩) := by
          -- Partition Fin (r + (s + 1)) into {k < r - 1}, {r - 1 ≤ k < r + s}, {k = r + s} (where λ = 0)
          have hcard : Fintype.card (Fin r ⊕ Fin (s + 1)) = r + (s + 1) := by simp
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))) => k.val < r - 1)]
          congr 1
          · refine (Finset.sum_bij (fun (a : Fin (r - 1)) _ =>
                (⟨a.val, by simp; omega⟩ : Fin (Fintype.card (Fin r ⊕ Fin (s + 1)))))
              (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
              (fun a₁ _ a₂ _ h => Fin.ext (Fin.mk.inj h))
              (fun k hk => ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)).symm
          · rw [← Finset.sum_filter_add_sum_filter_not _
              (fun k : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))) => k.val < r + s)]
            have hlast_zero : ∑ k ∈ (Finset.univ.filter fun k : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))) => ¬k.val < r - 1).filter
                (fun k => ¬k.val < r + s), hL1.eigenvalues₀ k = 0 := by
              apply Finset.sum_eq_zero; intro k hk
              have hk1 := (Finset.mem_filter.mp hk).2
              have heq_last : k = ⟨Fintype.card (Fin r ⊕ Fin (s + 1)) - 1, by simp⟩ := by
                ext; have := k.isLt; simp at this ⊢; omega
              rw [heq_last]; exact hlast0
            rw [hlast_zero, add_zero]
            refine (Finset.sum_bij (fun (b : Fin (s + 1)) _ =>
                (⟨r + s - 1 - b.val, by simp; omega⟩ : Fin (Fintype.card (Fin r ⊕ Fin (s + 1)))))
              (fun b _ => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                omega)
              (fun b₁ _ b₂ _ h => by
                have := Fin.mk.inj h; ext; omega)
              (fun k hk => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                refine ⟨⟨r + s - 1 - k.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
              (fun _ _ => rfl)).symm
        have hbot_sum : ∑ b : Fin (s + 1), hL1.eigenvalues₀ ⟨r + s - 1 - b.val, by simp; omega⟩ =
            ((s + 1 : ℕ) : ℝ) * ((r : ℝ) + ((s + 1 : ℕ) : ℝ)) -
            ∑ b : Fin (s + 1), (splitLap_isHermitian Ac).eigenvalues₀ ⟨b.val, by simp; omega⟩ := by
          have hpt : ∀ b : Fin (s + 1), hL1.eigenvalues₀ ⟨r + s - 1 - b.val, by simp; omega⟩ =
              ((r : ℝ) + ((s + 1 : ℕ) : ℝ)) - (splitLap_isHermitian Ac).eigenvalues₀ ⟨b.val, by simp; omega⟩ :=
            fun b => by linarith [hAc_eigs b]
          simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have htop_r1_le : ∑ a : Fin (r - 1), hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ ≤
            (r : ℝ) * ((r : ℝ) - 1) + ∑ i : Fin r, ∑ j : Fin (s + 1), A i j := by
          nlinarith
        -- Since λ_{r-2} ≥ r > λ_{r-1}, the positive-part sum equals ∑_{a < r - 1} (λ_a - r)!
        have hge_r2 := L1_eig_r_sub_two_ge hr2 A hA0
        have hsum_top_r1 : ∑ k : Fin (Fintype.card (Fin r ⊕ Fin (s + 1))),
            max (hL1.eigenvalues₀ k - (r : ℝ)) 0 =
            ∑ a : Fin (r - 1), (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - (r : ℝ)) := by
          rw [hsum_top_r]
          have h1 : ∀ a : Fin r, max (hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - (r : ℝ)) 0 =
              if a.val < r - 1 then hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ - (r : ℝ) else 0 := by
            intro a
            by_cases ha : a.val < r - 1
            · rw [if_pos ha]
              have hge : (r : ℝ) ≤ hL1.eigenvalues₀ ⟨a.val, by simp; omega⟩ :=
                le_trans hge_r2 (hL1.eigenvalues₀_antitone (by change a.val ≤ r - 2; omega))
              exact max_eq_left (by linarith)
            · rw [if_neg ha]
              have haeq : (⟨a.val, by simp; omega⟩ : Fin (Fintype.card (Fin r ⊕ Fin (s + 1)))) =
                  ⟨r - 1, by simp; omega⟩ := by ext; dsimp; omega
              rw [haeq]; exact max_eq_right (by linarith)
          simp_rw [h1, ← Finset.sum_filter]
          refine (Finset.sum_bij (fun (a : Fin (r - 1)) _ => (⟨a.val, by omega⟩ : Fin r))
            (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
            (fun a₁ _ a₂ _ h => Fin.ext (Fin.mk.inj h))
            (fun a ha => ⟨⟨a.val, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)).symm
        rw [hsum_top_r1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_fin]
        have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hr_cast]
        linarith

/-- General-`k` split-graph quadratic-form bound on `Fin n`: for ANY split graph `H` on `Fin n`
    with clique `{i < r}` (`1 ≤ r < n`) and independent set `{j ≥ r}`, and ANY orthonormal family
    `u : Fin k → Fin n → ℝ`, `∑ a, u_aᵀ L_H u_a ≤ k * r + E_H(K, S)`. -/
lemma split_graph_quad_bound_fin {n k r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hclique : ∀ i j : Fin n, i.val < r → j.val < r → i ≠ j → H.Adj i j)
    (hindep : ∀ i j : Fin n, r ≤ i.val → r ≤ j.val → ¬ H.Adj i j)
    (u : Fin k → (Fin n → ℝ))
    (horth : ∀ a b : Fin k, dotProduct (u a) (u b) = if a = b then 1 else 0) :
    ∑ a : Fin k, dotProduct (u a) ((H.lapMatrix ℝ).mulVec (u a)) ≤
      (k : ℝ) * (r : ℝ) +
        ((Finset.univ.filter fun p : Fin n × Fin n => p.1.val < r ∧ r ≤ p.2.val ∧ H.Adj p.1 p.2).card : ℝ) := by
  let s := n - r
  let e : (Fin r ⊕ Fin s) ≃ Fin n :=
    { toFun := fun x => match x with
        | .inl i => ⟨i.val, by omega⟩
        | .inr j => ⟨r + j.val, by omega⟩
      invFun := fun v => if h : v.val < r then .inl ⟨v.val, h⟩ else .inr ⟨v.val - r, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl i => simp [i.isLt]
        | inr j =>
          have hnot : ¬ r + j.val < r := by omega
          simp [hnot]
      right_inv := fun v => by
        by_cases h : v.val < r
        · simp [h]
        · simp [h]; ext; dsimp; omega }
  let A : Fin r → Fin s → ℝ := fun i j => if H.Adj (e (.inl i)) (e (.inr j)) then 1 else 0
  have hA : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j => by
    dsimp [A]; split_ifs <;> simp
  -- Show H.lapMatrix ℝ = Matrix.reindex e e (splitLap A)
  have hmat : H.lapMatrix ℝ = Matrix.reindex e e (splitLap A) := by
    have hdeg_inl : ∀ i : Fin r, (H.degree (e (.inl i)) : ℝ) = ((r : ℝ) - 1) + ∑ j : Fin s, A i j := by
      intro i
      have hdeg_eq : (H.degree (e (.inl i)) : ℝ) =
          ∑ v : Fin n, if H.Adj (e (.inl i)) v then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter]
        have hset : Finset.univ.filter (fun v => H.Adj (e (.inl i)) v) = H.neighborFinset (e (.inl i)) := by
          ext v; simp [SimpleGraph.mem_neighborFinset]
        rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
      rw [hdeg_eq, ← Fintype.sum_equiv e (fun x => if H.Adj (e (.inl i)) (e x) then (1 : ℝ) else 0)
        (fun v => if H.Adj (e (.inl i)) v then (1 : ℝ) else 0) (fun _ => rfl), Fintype.sum_sum_type]
      have h1 : (∑ i' : Fin r, if H.Adj (e (.inl i)) (e (.inl i')) then (1 : ℝ) else 0) = (r : ℝ) - 1 := by
        have hpt : ∀ i' : Fin r, (if H.Adj (e (.inl i)) (e (.inl i')) then (1 : ℝ) else 0) =
            1 - if i' = i then 1 else 0 := by
          intro i'
          by_cases h : i' = i
          · subst h; simp
          · have hne : e (.inl i) ≠ e (.inl i') := fun h' => h (Sum.inl.inj (e.injective h')).symm
            have hadj : H.Adj (e (.inl i)) (e (.inl i')) := hclique _ _ i.isLt i'.isLt hne
            simp [h, hadj]
        simp_rw [hpt]
        simp [Finset.sum_sub_distrib]
      rw [h1]
    have hdeg_inr : ∀ j : Fin s, (H.degree (e (.inr j)) : ℝ) = ∑ i : Fin r, A i j := by
      intro j
      have hdeg_eq : (H.degree (e (.inr j)) : ℝ) =
          ∑ v : Fin n, if H.Adj (e (.inr j)) v then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter]
        have hset : Finset.univ.filter (fun v => H.Adj (e (.inr j)) v) = H.neighborFinset (e (.inr j)) := by
          ext v; simp [SimpleGraph.mem_neighborFinset]
        rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
      rw [hdeg_eq, ← Fintype.sum_equiv e (fun x => if H.Adj (e (.inr j)) (e x) then (1 : ℝ) else 0)
        (fun v => if H.Adj (e (.inr j)) v then (1 : ℝ) else 0) (fun _ => rfl), Fintype.sum_sum_type]
      have h2 : ∑ j' : Fin s, (if H.Adj (e (.inr j)) (e (.inr j')) then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j' _
        have hno : ¬ H.Adj (e (.inr j)) (e (.inr j')) := hindep _ _ (by dsimp [e]; omega) (by dsimp [e]; omega)
        simp [hno]
      rw [h2, add_zero]
      apply Finset.sum_congr rfl; intro i _
      simp only [A, SimpleGraph.adj_comm]
    ext v₁ v₂
    have hv1 : v₁ = e (e.symm v₁) := (e.apply_symm_apply v₁).symm
    have hv2 : v₂ = e (e.symm v₂) := (e.apply_symm_apply v₂).symm
    conv_lhs => rw [hv1, hv2]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    cases e.symm v₁ with
    | inl i₁ =>
      cases e.symm v₂ with
      | inl i₂ =>
        by_cases h : i₁ = i₂
        · subst h; simp [splitLap, hdeg_inl]
        · have hne : e (.inl i₁) ≠ e (.inl i₂) := fun h' => h (Sum.inl.inj (e.injective h'))
          have hadj : H.Adj (e (.inl i₁)) (e (.inl i₂)) := hclique _ _ i₁.isLt i₂.isLt hne
          simp [splitLap, h, hne, hadj]
      | inr j₂ =>
        have hne : e (.inl i₁) ≠ e (.inr j₂) := fun h => by have := e.injective h; cases this
        simp [splitLap, A, hne]
    | inr j₁ =>
      cases e.symm v₂ with
      | inl i₂ =>
        have hne : e (.inr j₁) ≠ e (.inl i₂) := fun h => by have := e.injective h; cases this
        simp [splitLap, A, hne, SimpleGraph.adj_comm]
      | inr j₂ =>
        by_cases h : j₁ = j₂
        · subst h; simp [splitLap, hdeg_inr]
        · have hne : e (.inr j₁) ≠ e (.inr j₂) := fun h' => h (Sum.inr.inj (e.injective h'))
          have hno : ¬ H.Adj (e (.inr j₁)) (e (.inr j₂)) := hindep _ _ (by dsimp [e]; omega) (by dsimp [e]; omega)
          simp [splitLap, h, hne, hno]
  -- Count cut edges = ∑ i, ∑ j, A i j
  have hcut_eq : ((Finset.univ.filter fun p : Fin n × Fin n => p.1.val < r ∧ r ≤ p.2.val ∧ H.Adj p.1 p.2).card : ℝ) =
      ∑ i : Fin r, ∑ j : Fin s, A i j := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one, Finset.sum_filter, Fintype.sum_prod_type]
    have h1 : ∑ v₁ : Fin n, ∑ v₂ : Fin n, (if v₁.val < r ∧ r ≤ v₂.val ∧ H.Adj v₁ v₂ then (1 : ℝ) else 0) =
        ∑ x : Fin r ⊕ Fin s, ∑ y : Fin r ⊕ Fin s,
          (if (e x).val < r ∧ r ≤ (e y).val ∧ H.Adj (e x) (e y) then (1 : ℝ) else 0) := by
      refine (Fintype.sum_equiv e _ _ fun x => ?_).symm
      exact Fintype.sum_equiv e _ _ fun y => rfl
    rw [h1, Fintype.sum_sum_type]
    have h2 : ∑ j : Fin s, ∑ y : Fin r ⊕ Fin s,
        (if (e (.inr j)).val < r ∧ r ≤ (e y).val ∧ H.Adj (e (.inr j)) (e y) then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro y _
      have : ¬ (e (.inr j)).val < r := by dsimp [e]; omega
      simp [this]
    rw [h2, add_zero]
    apply Finset.sum_congr rfl; intro i _
    rw [Fintype.sum_sum_type]
    have h3 : ∑ i' : Fin r, (if (e (.inl i)).val < r ∧ r ≤ (e (.inl i')).val ∧ H.Adj (e (.inl i)) (e (.inl i')) then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i' _
      have : ¬ r ≤ (e (.inl i')).val := by dsimp [e]; omega
      simp [this]
    rw [h3, zero_add]
    apply Finset.sum_congr rfl; intro j _
    have hi : (e (.inl i)).val < r := i.isLt
    have hj : r ≤ (e (.inr j)).val := by dsimp [e]; omega
    simp [A, hi, hj]
  -- Apply sum_quad_le_sum_pos_eig + eigenvalues₀_reindex + split_graph_pos_eig_sum_le!
  have hq := sum_quad_le_sum_pos_eig (H.isHermitian_lapMatrix (R := ℝ)) u horth (r : ℝ)
  have heig_sum : ∑ j : Fin (Fintype.card (Fin n)),
      max ((H.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ j - (r : ℝ)) 0 =
      ∑ j : Fin (Fintype.card (Fin r ⊕ Fin s)),
        max ((splitLap_isHermitian A).eigenvalues₀ j - (r : ℝ)) 0 := by
    have hB : (Matrix.reindex e e (splitLap A)).IsHermitian := hmat ▸ H.isHermitian_lapMatrix (R := ℝ)
    refine (Finset.sum_bij (fun j _ => Fin.cast (Fintype.card_congr e) j)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨Fin.cast (Fintype.card_congr e).symm j, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => ?_)).symm
    have hre := eigenvalues₀_reindex (splitLap_isHermitian A) e hB j
    have hEq : (H.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ (Fin.cast (Fintype.card_congr e) j) =
        hB.eigenvalues₀ (Fin.cast (Fintype.card_congr e) j) := by congr 1
    rw [hEq, hre]
  have hbai := split_graph_pos_eig_sum_le s r hr1 A hA
  linarith

end BaiHomotopy



/-- Quadratic form of the graph Laplacian in terms of ordered adjacent pairs. -/
private lemma lap_quad_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℝ) :
    dotProduct v ((G.lapMatrix ℝ).mulVec v) =
      (∑ a : V, ∑ b : V, if G.Adj a b then (v a - v b) ^ 2 else 0) / 2 := by
  rw [← SimpleGraph.lapMatrix_toLinearMap₂' (R := ℝ) (G := G) v, Matrix.toLinearMap₂'_apply']

/-- The all-ones vector is in the kernel of the graph Laplacian. -/
private lemma lap_mulVec_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).mulVec (fun _ => (1 : ℝ)) = 0 := by
  ext v
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, SimpleGraph.lapMatrix,
    Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  have hdeg : (∑ x : V, if G.Adj v x then (1 : ℝ) else 0) = (G.degree v : ℝ) := by
    rw [← Finset.sum_filter]
    have hset : Finset.univ.filter (fun x => G.Adj v x) = G.neighborFinset v := by
      ext x; simp [SimpleGraph.mem_neighborFinset]
    rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  linarith

/-- Sum of `1` over ordered adjacent pairs equals twice the number of edges. -/
private lemma sum_adj_one_eq_twice_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ a : V, ∑ b : V, if G.Adj a b then (1 : ℝ) else 0) = 2 * (G.edgeFinset.card : ℝ) := by
  have h1 : ∀ a : V, (∑ b : V, if G.Adj a b then (1 : ℝ) else 0) = (G.degree a : ℝ) := by
    intro a
    rw [← Finset.sum_filter]
    have hset : Finset.univ.filter (fun b => G.Adj a b) = G.neighborFinset a := by
      ext b; simp [SimpleGraph.mem_neighborFinset]
    rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  simp_rw [h1]
  have h2 : (∑ a : V, (G.degree a : ℝ)) = ((∑ a : V, G.degree a : ℕ) : ℝ) := by push_cast; rfl
  rw [h2, G.sum_degrees_eq_twice_card_edges]
  push_cast
  ring

/-- Kothari–Tudose (2026) general-`k` projection inequality, proved from the split-graph
    quadratic-form bound `hsplit_bound`. -/
private lemma projection_pos_sum_le {n k : ℕ} (hn : 2 ≤ n)
    (u : Fin k → (Fin n → ℝ))
    (horth : ∀ a b : Fin k, dotProduct (u a) (u b) = if a = b then 1 else 0)
    (hsum0 : ∀ a : Fin k, ∑ i : Fin n, u a i = 0)
    (hanti : Antitone (fun i : Fin n => ∑ a : Fin k, u a i ^ 2))
    (hsplit_bound : ∀ (r : ℕ), 1 ≤ r → r < n →
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        (∀ i j : Fin n, i.val < r → j.val < r → i ≠ j → H.Adj i j) →
        (∀ i j : Fin n, r ≤ i.val → r ≤ j.val → ¬ H.Adj i j) →
        ∑ c : Fin k, dotProduct (u c) ((H.lapMatrix ℝ).mulVec (u c)) ≤
          (k : ℝ) * (r : ℝ) +
            ((Finset.univ.filter fun p : Fin n × Fin n => p.1.val < r ∧ r ≤ p.2.val ∧ H.Adj p.1 p.2).card : ℝ)) :
    (∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then max ((∑ c : Fin k, (u c i - u c j) ^ 2) - 1) 0 else 0) ≤
      (k : ℝ) * ((k : ℝ) + 1) := by
  let P : Fin n → Fin n → ℝ := fun i j => ∑ c : Fin k, u c i * u c j
  let a : Fin n → Fin n → ℝ := fun i j => ∑ c : Fin k, (u c i - u c j) ^ 2
  let M : Fin n → Fin n → ℝ := fun i j => if i ≠ j then a i j - 1 else 0
  let v : Fin n → ℝ := fun i => (n : ℝ) * P i i - (k : ℝ)
  have hP_diag : ∀ i, P i i = ∑ c : Fin k, u c i ^ 2 := fun i => by
    simp only [P]
    apply Finset.sum_congr rfl; intro c _; ring
  have ha_eq : ∀ i j, a i j = P i i + P j j - 2 * P i j := fun i j => by
    simp only [a, P]
    have hpt : ∀ c : Fin k, (u c i - u c j) ^ 2 =
        u c i * u c i + u c j * u c j - 2 * (u c i * u c j) := fun c => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hP_symm : ∀ i j, P i j = P j i := fun i j => by
    simp only [P]
    apply Finset.sum_congr rfl; intro c _; ring
  have hP_trace : ∑ i : Fin n, P i i = (k : ℝ) := by
    simp only [P]
    rw [Finset.sum_comm]
    have h1 : ∀ c : Fin k, ∑ i : Fin n, u c i * u c i = 1 := fun c => by
      simpa [dotProduct] using horth c c
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hP_row : ∀ i : Fin n, ∑ j : Fin n, P i j = 0 := by
    intro i
    simp only [P]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro c _
    rw [← Finset.mul_sum, hsum0 c, mul_zero]
  have hP_col : ∀ j : Fin n, ∑ i : Fin n, P i j = 0 := by
    intro j
    simp_rw [hP_symm]
    exact hP_row j
  have hP_sq : ∑ i : Fin n, ∑ j : Fin n, P i j ^ 2 = (k : ℝ) := by
    have h1 : ∀ i j : Fin n, P i j ^ 2 =
        ∑ c : Fin k, ∑ d : Fin k, (u c i * u d i) * (u c j * u d j) := by
      intro i j
      simp only [P, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _; ring
    simp_rw [h1]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ c : Fin k, ∑ d : Fin k, (u c i * u d i) * (u c j * u d j)
        = ∑ i : Fin n, ∑ c : Fin k, ∑ d : Fin k, (u c i * u d i) * (∑ j : Fin n, u c j * u d j) := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d _
          rw [← Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ c : Fin k, u c i * u c i := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro c _
          have hinner : ∀ d : Fin k, (u c i * u d i) * (∑ j : Fin n, u c j * u d j) =
              if c = d then u c i * u c i else 0 := by
            intro d
            have hd : ∑ j : Fin n, u c j * u d j = if c = d then 1 else 0 := by
              simpa [dotProduct] using horth c d
            rw [hd]
            split_ifs with hcd
            · subst hcd; ring
            · ring
          simp_rw [hinner]
          simp
      _ = ∑ c : Fin k, ∑ i : Fin n, u c i * u c i := Finset.sum_comm
      _ = (k : ℝ) := by
          have h2 : ∀ c : Fin k, ∑ i : Fin n, u c i * u c i = 1 := fun c => by
            simpa [dotProduct] using horth c c
          simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  -- Step 1: Projection identity: ∑_{i ≠ j} (a_{ij}^2 - (P_{ii} - P_{jj})^2) = 4 * k * (k + 1)
  have hkey_id : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then a i j ^ 2 - (P i i - P j j) ^ 2 else 0) =
      4 * (k : ℝ) * ((k : ℝ) + 1) := by
    have hdiag0 : ∀ i : Fin n, a i i ^ 2 - (P i i - P i i) ^ 2 = 0 := by
      intro i; simp [a]
    have hrem : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then a i j ^ 2 - (P i i - P j j) ^ 2 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (a i j ^ 2 - (P i i - P j j) ^ 2) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      split_ifs with hij
      · rfl
      · push Not at hij; rw [hij, hdiag0]
    rw [hrem]
    have hexp : ∀ i j, a i j ^ 2 - (P i i - P j j) ^ 2 =
        4 * P i i * P j j - 4 * P i i * P i j - 4 * P j j * P i j + 4 * P i j ^ 2 := by
      intro i j; rw [ha_eq]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have t1 : ∑ i : Fin n, ∑ j : Fin n, 4 * P i i * P j j = 4 * (k : ℝ) ^ 2 := by
      have : ∀ i, ∑ j : Fin n, 4 * P i i * P j j = 4 * P i i * ∑ j : Fin n, P j j := fun i => by
        rw [← Finset.mul_sum]
      simp_rw [this, hP_trace, ← Finset.sum_mul, ← Finset.mul_sum, hP_trace]; ring
    have t2 : ∑ i : Fin n, ∑ j : Fin n, 4 * P i i * P i j = 0 := by
      have : ∀ i, ∑ j : Fin n, 4 * P i i * P i j = 4 * P i i * ∑ j : Fin n, P i j := fun i => by
        rw [← Finset.mul_sum]
      simp_rw [this, hP_row, mul_zero, Finset.sum_const_zero]
    have t3 : ∑ i : Fin n, ∑ j : Fin n, 4 * P j j * P i j = 0 := by
      rw [Finset.sum_comm]
      have : ∀ j, ∑ i : Fin n, 4 * P j j * P i j = 4 * P j j * ∑ i : Fin n, P i j := fun j => by
        rw [← Finset.mul_sum]
      simp_rw [this, hP_col, mul_zero, Finset.sum_const_zero]
    have t4 : ∑ i : Fin n, ∑ j : Fin n, 4 * P i j ^ 2 = 4 * (k : ℝ) := by
      simp_rw [← Finset.mul_sum, hP_sq]
    linarith
  -- Step 2: Scalar identity: max (x - 1) 0 = (x^2 - (1 - |x - 1|)^2) / 4
  have hmax_id : ∀ x : ℝ, max (x - 1) 0 = (x ^ 2 - (1 - |x - 1|) ^ 2) / 4 := by
    intro x
    by_cases hx : 1 ≤ x
    · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
  suffices hmain : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then (P i i - P j j) ^ 2 else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then (1 - |a i j - 1|) ^ 2 else 0) by
    have hsum : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then max (a i j - 1) 0 else 0) =
        (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then a i j ^ 2 - (1 - |a i j - 1|) ^ 2 else 0) / 4 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _
      split_ifs
      · exact hmax_id (a i j)
      · simp
    rw [hsum]
    have hdiff :
        ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then a i j ^ 2 - (1 - |a i j - 1|) ^ 2 else 0) =
        (∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then a i j ^ 2 - (P i i - P j j) ^ 2 else 0)) +
        (∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then (P i i - P j j) ^ 2 else 0)) -
        (∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then (1 - |a i j - 1|) ^ 2 else 0)) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    linarith
  -- Step 3: Express in terms of v_i = n * P_{ii} - k
  have hv_sum : ∑ i : Fin n, v i = 0 := by
    simp only [v, Finset.sum_sub_distrib, ← Finset.mul_sum, hP_trace, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hv_anti : Antitone v := by
    intro i j hij
    have h := hanti hij
    simp only [v, hP_diag]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hv_diff : ∀ i j, v i - v j = (n : ℝ) * (P i i - P j j) := fun i j => by simp [v]; ring
  have hv_norm : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then (v i - v j) ^ 2 else 0) =
      2 * (n : ℝ) * ∑ i : Fin n, v i ^ 2 := by
    have hrem : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then (v i - v j) ^ 2 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (v i - v j) ^ 2 := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      split_ifs with hij
      · rfl
      · push Not at hij; simp [hij]
    rw [hrem]
    have hexp : ∀ i j, (v i - v j) ^ 2 = v i ^ 2 - 2 * v i * v j + v j ^ 2 := fun i j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have s1 : ∑ i : Fin n, ∑ _j : Fin n, v i ^ 2 = (n : ℝ) * ∑ i : Fin n, v i ^ 2 := by
      simp [Finset.mul_sum]
    have s2 : ∑ i : Fin n, ∑ j : Fin n, 2 * v i * v j = 0 := by
      have : ∀ i, ∑ j : Fin n, 2 * v i * v j = 2 * v i * ∑ j : Fin n, v j := fun i => by
        rw [Finset.mul_sum]
      simp_rw [this, hv_sum, mul_zero, Finset.sum_const_zero]
    have s3 : ∑ _i : Fin n, ∑ j : Fin n, v j ^ 2 = (n : ℝ) * ∑ j : Fin n, v j ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  -- Step 4: Prefix routing inequality for each 1 ≤ r < n via hsplit_bound
  have hM_row : ∀ i : Fin n, ∑ j : Fin n, M i j = (n : ℝ) * P i i + ((k : ℝ) + 1) - (n : ℝ) := by
    intro i
    have h1 : ∑ j : Fin n, M i j =
        ∑ j : Fin n, (a i j - 1) - (a i i - 1) := by
      have hite : ∀ j : Fin n, M i j = (a i j - 1) - (if j = i then a i i - 1 else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij; simp [M]
        · simp [M, hij, Ne.symm hij]
      simp_rw [hite, Finset.sum_sub_distrib]
      simp
    rw [h1]
    have ha0 : a i i = 0 := by simp [a]
    rw [ha0]
    simp_rw [ha_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp [Finset.sum_const, nsmul_eq_mul, hP_trace, ← Finset.mul_sum, hP_row]
    ring
  have hprefix : ∀ (r : ℕ), 1 ≤ r → r < n →
      (∑ i : Fin n, if i.val < r then v i else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ r ≤ j.val then |M i j| else 0) ≤
        (r : ℝ) * ((n : ℝ) - (r : ℝ)) := by
    intro r hr1 hr2
    let H : SimpleGraph (Fin n) :=
      { Adj := fun i j => i ≠ j ∧
          ((i.val < r ∧ j.val < r) ∨
           (i.val < r ∧ r ≤ j.val ∧ 0 ≤ M i j) ∨
           (r ≤ i.val ∧ j.val < r ∧ 0 ≤ M j i))
        symm := ⟨by
          intro i j ⟨hne, h⟩
          refine ⟨hne.symm, ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact Or.inl ⟨h2, h1⟩
          · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
          · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)⟩
        loopless := ⟨fun i h => h.1 rfl⟩ }
    classical
    have hsplit_raw := hsplit_bound r hr1 hr2 H
      (fun i j hi hj hne => ⟨hne, Or.inl ⟨hi, hj⟩⟩)
      (fun i j hi hj ⟨_, h⟩ => by omega)
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, if H.Adj i j then a i j else 0) / 2 ≤
        (k : ℝ) * (r : ℝ) +
          ((Finset.univ.filter fun p : Fin n × Fin n => p.1.val < r ∧ r ≤ p.2.val ∧ H.Adj p.1 p.2).card : ℝ) := by
      have hquad : ∑ c : Fin k, dotProduct (u c) ((H.lapMatrix ℝ).mulVec (u c)) =
          (∑ i : Fin n, ∑ j : Fin n, if H.Adj i j then a i j else 0) / 2 := by
        simp_rw [lap_quad_eq]
        rw [← Finset.sum_div]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        by_cases hadj : H.Adj i j
        · simp [hadj, a]
        · simp [hadj]
      rwa [← hquad]
    set eCut : ℕ := (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1.val < r ∧ r ≤ p.2.val ∧ H.Adj p.1 p.2).card
    have hcard : eCut = (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1.val < r ∧ r ≤ p.2.val ∧ 0 ≤ M p.1 p.2).card := by
      change (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1.val < r ∧ r ≤ p.2.val ∧ H.Adj p.1 p.2).card = _
      congr 1; ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, H]
      constructor
      · rintro ⟨hi, hj, _, h⟩
        rcases h with ⟨_, h2⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩
        · omega
        · exact ⟨hi, hj, h3⟩
        · omega
      · rintro ⟨hi, hj, hM⟩
        refine ⟨hi, hj, ?_, Or.inr (Or.inl ⟨hi, hj, hM⟩)⟩
        intro heq; subst heq; omega
    have heCut_eq : (eCut : ℝ) =
        ∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ r ≤ j.val ∧ 0 ≤ M i j then (1 : ℝ) else 0 := by
      rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one, Finset.sum_filter, Fintype.sum_prod_type]
    have hHa_split :
        (∑ i : Fin n, ∑ j : Fin n, if H.Adj i j then a i j else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ j.val < r ∧ i ≠ j then M i j + 1 else 0) +
        2 * (∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ r ≤ j.val ∧ 0 ≤ M i j then M i j + 1 else 0) := by
      have hM_symm : ∀ i j, M i j = M j i := by
        intro i j
        by_cases hij : i = j
        · subst hij; simp [M]
        · have ha_sym : a i j = a j i := by
            simp only [a]; apply Finset.sum_congr rfl; intro c _; ring
          simp [M, hij, Ne.symm hij, ha_sym]
      have hterm : ∀ i j : Fin n, (if H.Adj i j then a i j else 0) =
          (if i.val < r ∧ j.val < r ∧ i ≠ j then M i j + 1 else 0) +
          (if i.val < r ∧ r ≤ j.val ∧ 0 ≤ M i j then M i j + 1 else 0) +
          (if r ≤ i.val ∧ j.val < r ∧ 0 ≤ M j i then M j i + 1 else 0) := by
        intro i j
        by_cases h1 : i.val < r <;> by_cases h2 : j.val < r <;> by_cases hne : i ≠ j
        · simp [H, h1, h2, hne, M, Nat.not_le.mpr h1, Nat.not_le.mpr h2]
        · push Not at hne; subst hne; simp [H, h1, Nat.not_le.mpr h1]
        · have hj : r ≤ j.val := Nat.le_of_not_lt h2
          by_cases hM : 0 ≤ M i j
          · simp [H, h1, h2, hj, hne, M, Nat.not_le.mpr h1]
          · simp [H, h1, h2, hj, hne, hM, Nat.not_le.mpr h1]
        · push Not at hne; subst hne; omega
        · have hi : r ≤ i.val := Nat.le_of_not_lt h1
          by_cases hM : 0 ≤ M j i
          · have hMi : M j i + 1 = a i j := by rw [← hM_symm]; simp [M, hne]
            simp [H, h1, h2, hi, hne, hM, hMi, Nat.not_le.mpr h2]
          · simp [H, h1, h2, hi, hne, hM, Nat.not_le.mpr h2]
        · push Not at hne; subst hne; omega
        · have hi : r ≤ i.val := Nat.le_of_not_lt h1
          have hj : r ≤ j.val := Nat.le_of_not_lt h2
          simp [H, h1, h2, hi, hj, hne]
        · push Not at hne; subst hne; simp [H, h1]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hswap : (∑ i : Fin n, ∑ j : Fin n, if r ≤ i.val ∧ j.val < r ∧ 0 ≤ M j i then M j i + 1 else 0) =
          ∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ r ≤ j.val ∧ 0 ≤ M i j then M i j + 1 else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        by_cases h1 : i.val < r <;> by_cases h2 : r ≤ j.val <;> by_cases h3 : 0 ≤ M i j <;> simp [h1, h2, h3]
      linarith
    have hK_card : (Finset.univ.filter fun i : Fin n => i.val < r).card = r := by
      have hbij : (Finset.univ.filter fun i : Fin n => i.val < r) =
          Finset.univ.map ⟨fun c : Fin r => ⟨c.val, by omega⟩, fun x y h => Fin.ext (Fin.mk.inj h)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨c, rfl⟩; exact c.isLt
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hKK_ones : (∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ j.val < r ∧ i ≠ j then (1 : ℝ) else 0) =
        (r : ℝ) * ((r : ℝ) - 1) := by
      have h1 : ∀ i : Fin n, (∑ j : Fin n, if i.val < r ∧ j.val < r ∧ i ≠ j then (1 : ℝ) else 0) =
          if i.val < r then (r : ℝ) - 1 else 0 := by
        intro i
        by_cases hi : i.val < r
        · have hsub : ∑ j : Fin n, (if i.val < r ∧ j.val < r ∧ i ≠ j then (1 : ℝ) else 0) =
              (∑ j : Fin n, if j.val < r then (1 : ℝ) else 0) - 1 := by
            have hpt : ∀ j : Fin n, (if i.val < r ∧ j.val < r ∧ i ≠ j then (1 : ℝ) else 0) =
                (if j.val < r then (1 : ℝ) else 0) - (if j = i then 1 else 0) := by
              intro j
              by_cases hj : j = i
              · subst hj; simp [hi]
              · simp [hi, hj, Ne.symm hj]
            simp_rw [hpt, Finset.sum_sub_distrib]
            simp
          rw [if_pos hi, hsub, ← Finset.sum_filter, Finset.sum_const, hK_card, nsmul_eq_mul, mul_one]
        · simp [hi]
      simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, hK_card, nsmul_eq_mul]
    have hsum_v : (∑ i : Fin n, if i.val < r then v i else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i.val < r then M i j else 0) +
        (r : ℝ) * ((n : ℝ) - 2 * (k : ℝ) - 1) := by
      have hpt : ∀ i : Fin n, (if i.val < r then v i else 0) =
          (∑ j : Fin n, if i.val < r then M i j else 0) +
          (if i.val < r then (n : ℝ) - 2 * (k : ℝ) - 1 else 0) := by
        intro i
        by_cases hi : i.val < r
        · simp only [if_pos hi, hM_row i, v]; ring
        · simp [hi]
      simp_rw [hpt, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, hK_card, nsmul_eq_mul]
    have hM_split : (∑ i : Fin n, ∑ j : Fin n, if i.val < r then M i j else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ j.val < r ∧ i ≠ j then M i j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ r ≤ j.val then M i j else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases h1 : i.val < r <;> by_cases h2 : j.val < r <;> by_cases hne : i ≠ j
      · simp [h1, h2, hne, Nat.not_le.mpr h2]
      · push Not at hne; subst hne; simp [M, h1, Nat.not_le.mpr h1]
      · simp [h1, h2, Nat.le_of_not_lt h2]
      · push Not at hne; subst hne; omega
      · simp [h1]
      · simp [h1]
      · simp [h1]
      · simp [h1]
    have hM_abs :
        (∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ r ≤ j.val then M i j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ r ≤ j.val then |M i j| else 0) =
        2 * (∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ r ≤ j.val ∧ 0 ≤ M i j then M i j else 0) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      by_cases h1 : i.val < r <;> by_cases h2 : r ≤ j.val
      · by_cases hM : 0 ≤ M i j
        · simp [h1, h2, hM, abs_of_nonneg hM]; ring
        · simp [h1, h2, hM, abs_of_neg (lt_of_not_ge hM)]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hKK_plus :
        (∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ j.val < r ∧ i ≠ j then M i j + 1 else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ j.val < r ∧ i ≠ j then M i j else 0) +
        (r : ℝ) * ((r : ℝ) - 1) := by
      rw [← hKK_ones, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    have hKS_plus :
        (∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ r ≤ j.val ∧ 0 ≤ M i j then M i j + 1 else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i.val < r ∧ r ≤ j.val ∧ 0 ≤ M i j then M i j else 0) +
        (eCut : ℝ) := by
      rw [heCut_eq, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    linarith
  -- Step 5: Telescoping sum over r : Fin (n - 1)
  let dv : Fin (n - 1) → ℝ := fun r => v ⟨r.val, by omega⟩ - v ⟨r.val + 1, by omega⟩
  have hdv_nn : ∀ r : Fin (n - 1), 0 ≤ dv r := by
    intro r
    have : v ⟨r.val + 1, by omega⟩ ≤ v ⟨r.val, by omega⟩ :=
      hv_anti (show (⟨r.val, by omega⟩ : Fin n) ≤ ⟨r.val + 1, by omega⟩ by change r.val ≤ r.val + 1; omega)
    dsimp only [dv]; linarith
  have hdiff_tele : ∀ i j : Fin n, i.val ≤ j.val →
      v i - v j = ∑ r : Fin (n - 1), if i.val ≤ r.val ∧ r.val < j.val then dv r else 0 := by
    intro i j hij
    suffices h : ∀ d : ℕ, ∀ hd : i.val + d < n,
        v i - v ⟨i.val + d, hd⟩ =
          ∑ r : Fin (n - 1), if i.val ≤ r.val ∧ r.val < i.val + d then dv r else 0 by
      have h' := h (j.val - i.val) (by omega)
      have hj_eq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      have hval : i.val + (j.val - i.val) = j.val := by omega
      rw [hj_eq, hval] at h'
      exact h'
    intro d
    induction d with
    | zero =>
      intro hd
      have hi_eq : (⟨i.val + 0, hd⟩ : Fin n) = i := Fin.ext (by dsimp)
      rw [hi_eq, sub_self]
      symm
      apply Finset.sum_eq_zero; intro r _
      rw [if_neg]; omega
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      let r0 : Fin (n - 1) := ⟨i.val + d, by omega⟩
      have hstep : (∑ r : Fin (n - 1), if i.val ≤ r.val ∧ r.val < i.val + (d + 1) then dv r else 0) =
          (∑ r : Fin (n - 1), if i.val ≤ r.val ∧ r.val < i.val + d then dv r else 0) + dv r0 := by
        have hadd : ∀ r : Fin (n - 1),
            (if i.val ≤ r.val ∧ r.val < i.val + (d + 1) then dv r else 0) =
            (if i.val ≤ r.val ∧ r.val < i.val + d then dv r else 0) +
            (if r = r0 then dv r else 0) := by
          intro r
          by_cases hr : r = r0
          · subst hr; simp [r0]
          · have hne : r.val ≠ i.val + d := fun h => hr (Fin.ext h)
            by_cases h1 : i.val ≤ r.val ∧ r.val < i.val + d
            · simp [hr, h1, show r.val < i.val + (d + 1) by omega]
            · have h2 : ¬ (i.val ≤ r.val ∧ r.val < i.val + (d + 1)) := by omega
              simp [hr, h1, h2]
        simp_rw [hadd, Finset.sum_add_distrib]
        simp
      rw [hstep, ← hprev]
      dsimp only [dv, r0]
      have ha2 : (⟨i.val + d + 1, by omega⟩ : Fin n) = ⟨i.val + (d + 1), hd⟩ := Fin.ext (by dsimp; omega)
      rw [ha2]
      ring
  have htelescope_lhs : ∑ i : Fin n, v i ^ 2 =
      ∑ r : Fin (n - 1), dv r * (∑ i : Fin n, if i.val < r.val + 1 then v i else 0) := by
    have htele : ∀ i : Fin n, v i = v ⟨n - 1, by omega⟩ +
        ∑ r : Fin (n - 1), if i.val < r.val + 1 then dv r else 0 := by
      intro i
      have h := hdiff_tele i ⟨n - 1, by omega⟩ (by dsimp; omega)
      have heq : (∑ r : Fin (n - 1), if i.val ≤ r.val ∧ r.val < n - 1 then dv r else 0) =
          ∑ r : Fin (n - 1), if i.val < r.val + 1 then dv r else 0 := by
        apply Finset.sum_congr rfl; intro r _
        have hr : r.val < n - 1 := r.isLt
        by_cases h1 : i.val ≤ r.val
        · simp [h1, hr, show i.val < r.val + 1 by omega]
        · simp [h1, show ¬ (i.val < r.val + 1) by omega]
      linarith
    calc ∑ i : Fin n, v i ^ 2
        = ∑ i : Fin n, v i * v i := by simp_rw [sq]
      _ = ∑ i : Fin n, (v ⟨n - 1, by omega⟩ * v i +
            ∑ r : Fin (n - 1), if i.val < r.val + 1 then dv r * v i else 0) := by
          apply Finset.sum_congr rfl; intro i _
          conv_lhs => arg 1; rw [htele i]
          rw [add_mul, Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl; intro r _
          split_ifs <;> ring
      _ = v ⟨n - 1, by omega⟩ * (∑ i : Fin n, v i) +
            ∑ r : Fin (n - 1), ∑ i : Fin n, if i.val < r.val + 1 then dv r * v i else 0 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      _ = ∑ r : Fin (n - 1), dv r * (∑ i : Fin n, if i.val < r.val + 1 then v i else 0) := by
          rw [hv_sum, mul_zero, zero_add]
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          split_ifs <;> ring
  have htelescope_rhs :
      (∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then (1 - |M i j|) * (v i - v j) else 0) =
      ∑ r : Fin (n - 1), dv r *
        (∑ i : Fin n, ∑ j : Fin n, if i.val < r.val + 1 ∧ r.val + 1 ≤ j.val then 1 - |M i j| else 0) := by
    calc ∑ i : Fin n, ∑ j : Fin n, (if i.val < j.val then (1 - |M i j|) * (v i - v j) else 0)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin (n - 1),
            if i.val < r.val + 1 ∧ r.val + 1 ≤ j.val then dv r * (1 - |M i j|) else 0 := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          by_cases hij : i.val < j.val
          · rw [if_pos hij, hdiff_tele i j (le_of_lt hij), Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r _
            by_cases h1 : i.val ≤ r.val ∧ r.val < j.val
            · have h2 : i.val < r.val + 1 ∧ r.val + 1 ≤ j.val := by omega
              simp [h1, h2]; ring
            · simp [h1]
          · rw [if_neg hij]
            symm
            apply Finset.sum_eq_zero; intro r _
            rw [if_neg]; omega
      _ = ∑ r : Fin (n - 1), dv r *
            (∑ i : Fin n, ∑ j : Fin n, if i.val < r.val + 1 ∧ r.val + 1 ≤ j.val then 1 - |M i j| else 0) := by
          conv_lhs =>
            arg 2; ext i
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          split_ifs <;> ring
  have hroute : ∑ i : Fin n, v i ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then (1 - |M i j|) * (v i - v j) else 0 := by
    rw [htelescope_lhs, htelescope_rhs]
    apply Finset.sum_le_sum
    intro r _
    apply mul_le_mul_of_nonneg_left _ (hdv_nn r)
    set r' : ℕ := r.val + 1
    have hr1 : 1 ≤ r' := by omega
    have hr2 : r' < n := by omega
    have hK_card : (Finset.univ.filter fun i : Fin n => i.val < r').card = r' := by
      have hbij : (Finset.univ.filter fun i : Fin n => i.val < r') =
          Finset.univ.map ⟨fun c : Fin r' => ⟨c.val, by omega⟩, fun x y h => Fin.ext (Fin.mk.inj h)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨c, rfl⟩; exact c.isLt
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hS_card : (Finset.univ.filter fun j : Fin n => r' ≤ j.val).card = n - r' := by
      have hcompl : (Finset.univ.filter fun j : Fin n => r' ≤ j.val) =
          (Finset.univ.filter fun j : Fin n => j.val < r')ᶜ := by
        ext j; simp
      rw [hcompl, Finset.card_compl, hK_card, Fintype.card_fin]
    have hones : (∑ i : Fin n, ∑ j : Fin n, if i.val < r' ∧ r' ≤ j.val then (1 : ℝ) else 0) =
        (r' : ℝ) * ((n : ℝ) - (r' : ℝ)) := by
      have h1 : ∀ i : Fin n, (∑ j : Fin n, if i.val < r' ∧ r' ≤ j.val then (1 : ℝ) else 0) =
          if i.val < r' then ((n - r' : ℕ) : ℝ) else 0 := by
        intro i
        by_cases hi : i.val < r'
        · have hsub : (∑ j : Fin n, if i.val < r' ∧ r' ≤ j.val then (1 : ℝ) else 0) =
              ∑ j : Fin n, if r' ≤ j.val then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro j _; simp [hi]
          rw [if_pos hi, hsub, ← Finset.sum_filter, Finset.sum_const, hS_card, nsmul_eq_mul, mul_one]
        · simp [hi]
      simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, hK_card, nsmul_eq_mul]
      rw [Nat.cast_sub (by omega)]
    have hsub : (∑ i : Fin n, ∑ j : Fin n, if i.val < r' ∧ r' ≤ j.val then 1 - |M i j| else 0) =
        (r' : ℝ) * ((n : ℝ) - (r' : ℝ)) -
        (∑ i : Fin n, ∑ j : Fin n, if i.val < r' ∧ r' ≤ j.val then |M i j| else 0) := by
      rw [← hones, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    rw [hsub]
    linarith [hprefix r' hr1 hr2]
  have hroute2 : 2 * (∑ i : Fin n, v i ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (1 - |a i j - 1|) * |v i - v j| else 0 := by
    have hM_symm : ∀ i j, |M i j| = |M j i| := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [M]
      · have ha_sym : a i j = a j i := by
          simp only [a]; apply Finset.sum_congr rfl; intro c _; ring
        simp [M, hij, Ne.symm hij, ha_sym]
    have h2eq : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (1 - |a i j - 1|) * |v i - v j| else 0) =
        2 * (∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then (1 - |M i j|) * (v i - v j) else 0) := by
      have hsplit2 : ∀ i j : Fin n, (if i ≠ j then (1 - |a i j - 1|) * |v i - v j| else 0) =
          (if i.val < j.val then (1 - |M i j|) * (v i - v j) else 0) +
          (if j.val < i.val then (1 - |M j i|) * (v j - v i) else 0) := by
        intro i j
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · have hne : i ≠ j := fun h => by subst h; omega
          have hdv : 0 ≤ v i - v j := by
            have := hv_anti (show i ≤ j from le_of_lt hlt); linarith
          simp [hne, hlt, Nat.not_lt.mpr (le_of_lt hlt), M, abs_of_nonneg hdv]
        · have hij : i = j := Fin.ext heq
          subst hij; simp
        · have hne : i ≠ j := fun h => by subst h; omega
          have hdv : v i - v j ≤ 0 := by
            have := hv_anti (show j ≤ i from le_of_lt hgt); linarith
          have hMa : |M j i| = |a i j - 1| := by
            rw [← hM_symm]; simp [M, hne]
          simp [hne, hgt, Nat.not_lt.mpr (le_of_lt hgt), hMa, abs_of_nonpos hdv]
      simp_rw [hsplit2, Finset.sum_add_distrib]
      have hsw : (∑ i : Fin n, ∑ j : Fin n, if j.val < i.val then (1 - |M j i|) * (v j - v i) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then (1 - |M i j|) * (v i - v j) else 0 := by
        rw [Finset.sum_comm]
      linarith
    linarith
  -- Step 6: Cauchy-Schwarz
  set S_v : ℝ := ∑ i : Fin n, v i ^ 2
  by_cases hSv0 : S_v = 0
  · have hv0 : ∀ i : Fin n, v i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg (v c))).mp hSv0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp this
    have hPeq : ∀ i j : Fin n, P i i - P j j = 0 := by
      intro i j
      have h1 := hv_diff i j
      rw [hv0 i, hv0 j] at h1
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul : (n : ℝ) * (P i i - P j j) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hn0
    have hL0 : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (P i i - P j j) ^ 2 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      simp [hPeq i j]
    rw [hL0]
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    split_ifs <;> positivity
  · have hSv_pos : 0 < S_v := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hSv0)
    have hCS : (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then (1 - |a i j - 1|) * |v i - v j| else 0) ^ 2 ≤
        (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (1 - |a i j - 1|) ^ 2 else 0) *
        (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (v i - v j) ^ 2 else 0) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n × Fin n)))
        (f := fun p => if p.1 ≠ p.2 then 1 - |a p.1 p.2 - 1| else 0)
        (g := fun p => if p.1 ≠ p.2 then |v p.1 - v p.2| else 0)
      have h1 : (∑ p : Fin n × Fin n,
            (if p.1 ≠ p.2 then 1 - |a p.1 p.2 - 1| else 0) *
            (if p.1 ≠ p.2 then |v p.1 - v p.2| else 0)) =
          ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (1 - |a i j - 1|) * |v i - v j| else 0 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> ring
      have h2 : (∑ p : Fin n × Fin n, (if p.1 ≠ p.2 then 1 - |a p.1 p.2 - 1| else 0) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (1 - |a i j - 1|) ^ 2 else 0 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> simp
      have h3 : (∑ p : Fin n × Fin n, (if p.1 ≠ p.2 then |v p.1 - v p.2| else 0) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (v i - v j) ^ 2 else 0 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> simp [sq_abs]
      rwa [h1, h2, h3] at h
    set R := ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (1 - |a i j - 1|) ^ 2 else 0
    have hsq : (2 * S_v) ^ 2 ≤ R * (2 * (n : ℝ) * S_v) := by
      have hle : (2 * S_v) ^ 2 ≤
          (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (1 - |a i j - 1|) * |v i - v j| else 0) ^ 2 := by
        have h0 : 0 ≤ 2 * S_v := by linarith
        exact sq_le_sq' (by linarith) hroute2
      have hCS' : (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then (1 - |a i j - 1|) * |v i - v j| else 0) ^ 2 ≤ R * (2 * (n : ℝ) * S_v) := by
        rw [hv_norm] at hCS
        exact hCS
      exact hle.trans hCS'
    have hLHS : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then (P i i - P j j) ^ 2 else 0) =
        2 * S_v / (n : ℝ) := by
      have hsc : (n : ℝ) ^ 2 *
          (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (P i i - P j j) ^ 2 else 0) =
          2 * (n : ℝ) * S_v := by
        rw [← hv_norm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        split_ifs
        · rw [hv_diff]; ring
        · ring
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [eq_div_iff hn_pos.ne']
      have hmul : (n : ℝ) * ((∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (P i i - P j j) ^ 2 else 0) * (n : ℝ)) =
          (n : ℝ) * (2 * S_v) := by
        calc (n : ℝ) * ((∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (P i i - P j j) ^ 2 else 0) * (n : ℝ))
            = (n : ℝ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (P i i - P j j) ^ 2 else 0) := by ring
          _ = 2 * (n : ℝ) * S_v := hsc
          _ = (n : ℝ) * (2 * S_v) := by ring
      exact mul_left_cancel₀ hn_pos.ne' hmul
    rw [hLHS]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hn_pos]
    have hdiv : 2 * S_v * (2 * S_v) ≤ (R * (n : ℝ)) * (2 * S_v) := by
      calc 2 * S_v * (2 * S_v) = (2 * S_v) ^ 2 := by ring
        _ ≤ R * (2 * (n : ℝ) * S_v) := hsq
        _ = (R * (n : ℝ)) * (2 * S_v) := by ring
    exact le_of_mul_le_mul_right hdiv (by positivity)


/-- Any eigenvector of `G.lapMatrix ℝ` with nonzero eigenvalue sums to zero. -/
private lemma eigenvector_sum_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : Fin (Fintype.card V))
    (hne : (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ j ≠ 0) :
    ∑ v : V, eigVec₀ (G.isHermitian_lapMatrix (R := ℝ)) j v = 0 := by
  set hA := G.isHermitian_lapMatrix (R := ℝ)
  set x : V → ℝ := eigVec₀ hA j
  have h1 : dotProduct (fun _ : V => (1 : ℝ)) ((G.lapMatrix ℝ).mulVec x) =
      hA.eigenvalues₀ j * ∑ v : V, x v := by
    rw [mulVec_eigVec₀ hA j, dotProduct_smul, smul_eq_mul]
    simp [dotProduct, x]
  have h2 : dotProduct (fun _ : V => (1 : ℝ)) ((G.lapMatrix ℝ).mulVec x) = 0 := by
    have hT : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, lap_mulVec_one, zero_dotProduct]
  have h3 : hA.eigenvalues₀ j * ∑ v : V, x v = 0 := h1.symm.trans h2
  exact (mul_eq_zero.mp h3).resolve_left hne

/-- Brouwer's conjecture for all finite simple graphs `G` and all `1 ≤ t ≤ |V|`. -/
private theorem brouwer_main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∀ (t : ℕ) (ht : t ≤ Fintype.card V), 1 ≤ t →
        ∑ i : Fin t, (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ (Fin.castLE ht i) ≤
          (G.edgeFinset.card : ℝ) + (t : ℝ) * (t + 1) / 2 := by
  intro V _ _ G _ t ht ht1
  set n := Fintype.card V
  set hA := G.isHermitian_lapMatrix (R := ℝ)
  -- Step 1: Every Laplacian eigenvalue is nonnegative
  have hnn : ∀ j : Fin n, 0 ≤ hA.eigenvalues₀ j := by
    intro j
    have hq : dotProduct (eigVec₀ hA j) ((G.lapMatrix ℝ).mulVec (eigVec₀ hA j)) = hA.eigenvalues₀ j := by
      rw [mulVec_eigVec₀ hA j, dotProduct_smul, smul_eq_mul, dotProduct_eigVec₀ hA j j]
      simp
    rw [← hq, lap_quad_eq]
    apply div_nonneg _ (by norm_num)
    apply Finset.sum_nonneg; intro a _
    apply Finset.sum_nonneg; intro b _
    split_ifs <;> positivity
  -- Step 2: Count strictly positive eigenvalues among the top t
  set posSet : Finset (Fin t) := Finset.univ.filter fun i : Fin t => 0 < hA.eigenvalues₀ (Fin.castLE ht i)
  set k : ℕ := posSet.card
  have hkt : k ≤ t := by
    calc k = posSet.card := rfl
      _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_univ _
      _ = t := by simp
  by_cases hk0 : k = 0
  · have hall0 : ∀ i : Fin t, hA.eigenvalues₀ (Fin.castLE ht i) = 0 := by
      intro i
      have hnot : i ∉ posSet := by
        rw [Finset.card_eq_zero.mp hk0]; exact Finset.notMem_empty i
      simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hnn (Fin.castLE ht i))
    simp_rw [hall0, Finset.sum_const_zero]
    positivity
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hpos_iff : ∀ i : Fin t, 0 < hA.eigenvalues₀ (Fin.castLE ht i) ↔ i.val < k := by
      have hdown : ∀ i j : Fin t, i.val ≤ j.val → j ∈ posSet → i ∈ posSet := by
        intro i j hij hj
        simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hle : hA.eigenvalues₀ (Fin.castLE ht j) ≤ hA.eigenvalues₀ (Fin.castLE ht i) :=
          hA.eigenvalues₀_antitone (by exact hij)
        linarith
      have hset_eq : posSet = Finset.univ.filter (fun i : Fin t => i.val < k) := by
        have hsub : ∀ i : Fin t, i.val < k → i ∈ posSet := by
          intro i hi
          by_contra hnot
          have hsub_lt : posSet ⊆ Finset.univ.filter (fun j : Fin t => j.val < i.val) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hge
            exact hnot (hdown i j (Nat.le_of_not_lt hge) hj)
          have hcard_le := Finset.card_le_card hsub_lt
          have hcard_i : (Finset.univ.filter (fun j : Fin t => j.val < i.val)).card = i.val := by
            have hbij : (Finset.univ.filter fun j : Fin t => j.val < i.val) =
                Finset.univ.map ⟨fun c : Fin i.val => ⟨c.val, by omega⟩, fun x y h => Fin.ext (Fin.mk.inj h)⟩ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
              constructor
              · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
              · rintro ⟨c, rfl⟩; exact c.isLt
            rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
          omega
        have hcard_k : (Finset.univ.filter (fun i : Fin t => i.val < k)).card = k := by
          have hbij : (Finset.univ.filter fun i : Fin t => i.val < k) =
              Finset.univ.map ⟨fun c : Fin k => ⟨c.val, by omega⟩, fun x y h => Fin.ext (Fin.mk.inj h)⟩ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
            · rintro ⟨c, rfl⟩; exact c.isLt
          rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        exact (Finset.eq_of_subset_of_card_le (fun i hi => hsub i (Finset.mem_filter.mp hi).2)
          (by rw [hcard_k])).symm
      intro i
      have hmem : i ∈ posSet ↔ i ∈ Finset.univ.filter (fun j : Fin t => j.val < k) := by rw [hset_eq]
      simpa [posSet] using hmem
    -- Step 3: k < n because L *ᵥ 1 = 0 forces at least one 0 eigenvalue
    have hkn : k < n := by
      by_contra hge
      have hall_pos : ∀ j : Fin n, 0 < hA.eigenvalues₀ j := by
        intro j
        have hj_t : j.val < t := by omega
        exact (hpos_iff ⟨j.val, hj_t⟩).mpr (by dsimp; omega)
      have hdot0 : dotProduct (fun _ : V => (1 : ℝ)) ((G.lapMatrix ℝ).mulVec (fun _ : V => (1 : ℝ))) = 0 := by
        rw [lap_mulVec_one, dotProduct_zero]
      rw [quad_eq_sum_eigenvalues₀ hA (fun _ : V => (1 : ℝ))] at hdot0
      have hmin_pos : 0 < hA.eigenvalues₀ ⟨n - 1, by omega⟩ := hall_pos ⟨n - 1, by omega⟩
      have hge_min : ∑ j : Fin n, hA.eigenvalues₀ j * (dotProduct (fun _ : V => (1 : ℝ)) (eigVec₀ hA j)) ^ 2 ≥
          hA.eigenvalues₀ ⟨n - 1, by omega⟩ * ∑ j : Fin n, (dotProduct (fun _ : V => (1 : ℝ)) (eigVec₀ hA j)) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (by change j.val ≤ n - 1; omega)) (sq_nonneg _)
      have hparseval : ∑ j : Fin n, (dotProduct (fun _ : V => (1 : ℝ)) (eigVec₀ hA j)) ^ 2 = (n : ℝ) := by
        rw [← parseval_eigVec₀ hA (fun _ : V => (1 : ℝ))]
        simp [dotProduct, n]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    have hn2 : 2 ≤ n := by omega
    -- Step 4: Top t sum equals top k sum
    have hsum_eq : ∑ i : Fin t, hA.eigenvalues₀ (Fin.castLE ht i) =
        ∑ c : Fin k, hA.eigenvalues₀ ⟨c.val, by omega⟩ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin t => i.val < k)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin t => ¬ i.val < k),
          hA.eigenvalues₀ (Fin.castLE ht i) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hnot : ¬ i.val < k := (Finset.mem_filter.mp hi).2
        have hle : ¬ 0 < hA.eigenvalues₀ (Fin.castLE ht i) := fun h => hnot ((hpos_iff i).mp h)
        linarith [hnn (Fin.castLE ht i)]
      rw [hzero, add_zero]
      refine (Finset.sum_bij (fun (c : Fin k) _ => (⟨c.val, by omega⟩ : Fin t))
        (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.isLt⟩)
        (fun c₁ _ c₂ _ h => Fin.ext (Fin.mk.inj h))
        (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)).symm
    -- Step 5: Sort vertices by ∑ c, (w c x)^2 decreasing and apply projection_pos_sum_le
    let w : Fin k → (V → ℝ) := fun c => eigVec₀ hA ⟨c.val, by omega⟩
    let e0 : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin n)
    let diag0 : Fin n → ℝ := fun i => -(∑ c : Fin k, w c (e0 i) ^ 2)
    let σ : Equiv.Perm (Fin n) := Tuple.sort diag0
    let e : Fin n ≃ V := σ.trans e0
    let u : Fin k → (Fin n → ℝ) := fun c i => w c (e i)
    have horth : ∀ a b : Fin k, dotProduct (u a) (u b) = if a = b then 1 else 0 := by
      intro a b
      have h1 : dotProduct (u a) (u b) = dotProduct (w a) (w b) := by
        simpa [dotProduct, u] using Equiv.sum_comp e (fun x => w a x * w b x)
      rw [h1]
      have h2 := dotProduct_eigVec₀ hA ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
      by_cases hab : a = b
      · subst hab; simpa [w] using h2
      · have hne : (⟨a.val, by omega⟩ : Fin n) ≠ ⟨b.val, by omega⟩ := fun h => hab (Fin.ext (Fin.mk.inj h))
        simpa [w, hab, hne] using h2
    have hsum0 : ∀ c : Fin k, ∑ i : Fin n, u c i = 0 := by
      intro c
      have h1 : ∑ i : Fin n, u c i = ∑ x : V, w c x := Equiv.sum_comp e (w c)
      rw [h1]
      apply eigenvector_sum_zero G ⟨c.val, by omega⟩
      have hpos := (hpos_iff ⟨c.val, by omega⟩).mpr c.isLt
      exact ne_of_gt hpos
    have hanti : Antitone (fun i : Fin n => ∑ c : Fin k, u c i ^ 2) := by
      intro i j hij
      have hmono := Tuple.monotone_sort diag0 hij
      simp only [Function.comp_apply, diag0] at hmono
      simp only [u, e, Equiv.trans_apply]
      linarith
    have hproj := projection_pos_sum_le hn2 u horth hsum0 hanti
      (fun r hr1 hr2 H _ hcl hind => split_graph_quad_bound_fin hr1 hr2 H hcl hind u horth)
    -- Step 6: Express top k eigenvalue sum as (1/2) ∑_{G.Adj (e i) (e j)} ∑_c (u c i - u c j)^2
    have hquad_sum : ∑ c : Fin k, hA.eigenvalues₀ ⟨c.val, by omega⟩ =
        (∑ i : Fin n, ∑ j : Fin n,
          if G.Adj (e i) (e j) then ∑ c : Fin k, (u c i - u c j) ^ 2 else 0) / 2 := by
      have hper : ∀ c : Fin k, hA.eigenvalues₀ ⟨c.val, by omega⟩ =
          (∑ x : V, ∑ y : V, if G.Adj x y then (w c x - w c y) ^ 2 else 0) / 2 := by
        intro c
        rw [← lap_quad_eq G (w c)]
        change hA.eigenvalues₀ ⟨c.val, by omega⟩ =
          dotProduct (eigVec₀ hA ⟨c.val, by omega⟩) ((G.lapMatrix ℝ).mulVec (eigVec₀ hA ⟨c.val, by omega⟩))
        rw [mulVec_eigVec₀, dotProduct_smul, smul_eq_mul, dotProduct_eigVec₀]
        simp
      simp_rw [hper, ← Finset.sum_div]
      congr 1
      have hcomb : (∑ c : Fin k, ∑ x : V, ∑ y : V, if G.Adj x y then (w c x - w c y) ^ 2 else 0) =
          ∑ x : V, ∑ y : V, if G.Adj x y then ∑ c : Fin k, (w c x - w c y) ^ 2 else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _
        by_cases hadj : G.Adj x y <;> simp [hadj]
      rw [hcomb, ← Equiv.sum_comp e]
      apply Finset.sum_congr rfl; intro i _
      rw [← Equiv.sum_comp e]
    have hbound : (∑ i : Fin n, ∑ j : Fin n,
          if G.Adj (e i) (e j) then ∑ c : Fin k, (u c i - u c j) ^ 2 else 0) ≤
        (∑ i : Fin n, ∑ j : Fin n, if G.Adj (e i) (e j) then (1 : ℝ) else 0) +
        (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then max ((∑ c : Fin k, (u c i - u c j) ^ 2) - 1) 0 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro j _
      by_cases hadj : G.Adj (e i) (e j)
      · have hne : i ≠ j := fun h => by subst h; exact G.loopless.irrefl (e i) hadj
        rw [if_pos hadj, if_pos hadj, if_pos hne]
        linarith [le_max_left ((∑ c : Fin k, (u c i - u c j) ^ 2) - 1) 0]
      · rw [if_neg hadj, if_neg hadj, zero_add]
        split_ifs
        · exact le_max_right _ 0
        · exact le_rfl
    have hedges : (∑ i : Fin n, ∑ j : Fin n, if G.Adj (e i) (e j) then (1 : ℝ) else 0) =
        2 * (G.edgeFinset.card : ℝ) := by
      have := sum_adj_one_eq_twice_edges G
      rw [← Equiv.sum_comp e] at this
      have h2 : ∀ i : Fin n, (∑ b : V, if G.Adj (e i) b then (1 : ℝ) else 0) =
          ∑ j : Fin n, if G.Adj (e i) (e j) then (1 : ℝ) else 0 := fun i =>
        (Equiv.sum_comp e (fun b => if G.Adj (e i) b then (1 : ℝ) else 0)).symm
      simpa [h2] using this
    have hkt_real : (k : ℝ) * ((k : ℝ) + 1) ≤ (t : ℝ) * ((t : ℝ) + 1) := by
      have hkle : (k : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hkt
      nlinarith
    rw [hsum_eq, hquad_sum]
    linarith

end BrouwerFull

theorem OMA.solution : OMA.R_wp_brouwer_s_conjecture_R1.H3 := by
  intro V _ _ G _ t ht ht3 _
  exact BrouwerFull.brouwer_main V G t (by omega) (by omega)
