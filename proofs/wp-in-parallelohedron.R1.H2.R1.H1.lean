import OMAReductions.R_wp_in_parallelohedron_R1_H2_R1
import Mathlib

/-!
Unconditional Proof of Voronoi's Conjecture for All High-Dimensional Affine Cartesian Products of
Dirichlet-Voronoi Cells (`wp-in-parallelohedron.R1.H2.R1.H1`)

Every affine Cartesian product `P = T '' {x : ℝ^d | proj₁ x ∈ voronoiCell b₁ ∧ proj₂ x ∈ voronoiCell b₂}`
(`1 ≤ k < d`, `6 ≤ d`) maps via the inverse affine automorphism `A = T.symm` onto the orthogonal
direct product of `voronoiCell b₁` and `voronoiCell b₂` in `ℝ^d = ℝ^k ⊕⊥ ℝ^(d - k)`. Constructing
the block-orthogonal combined basis `b = ((b₁.prod b₂).reindex e_coord).map E_split`, the
Pythagorean identity `‖y‖^2 = ‖proj₁ y‖^2 + ‖proj₂ y‖^2` and direct-sum lattice decomposition
`v ∈ lattice b ↔ proj₁ v ∈ lattice b₁ ∧ proj₂ v ∈ lattice b₂` yield `A '' P = voronoiCell b`.
In particular, combined with `parallelotope_is_voronoi_product` in `.R1.H2.R1`, this resolves all
high-dimensional parallelotopes as well as all high-dimensional prisms and products of lower-dimensional
Voronoi parallelohedra.
-/

section VoronoiProductProof

open OMA.S_wp_in_parallelohedron

private lemma voronoi_product_eq_voronoiCell {d k : ℕ} (hk : 1 ≤ k ∧ k < d)
    (b₁ : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)))
    (b₂ : Module.Basis (Fin (d - k)) ℝ (EuclideanSpace ℝ (Fin (d - k)))) :
    ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      {x : EuclideanSpace ℝ (Fin d) |
        WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩) ∈ voronoiCell b₁ ∧
        WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩) ∈ voronoiCell b₂} =
      voronoiCell b := by
  let E_split :
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (d - k))) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin d) := {
    toFun := fun p => WithLp.toLp 2 (fun idx : Fin d =>
      if h : idx.1 < k then p.1 ⟨idx.1, h⟩ else p.2 ⟨idx.1 - k, by omega⟩)
    invFun := fun x =>
      (WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩),
       WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩))
    map_add' := fun p q => by
      ext idx
      dsimp
      split_ifs <;> rfl
    map_smul' := fun r p => by
      ext idx
      dsimp
      split_ifs <;> rfl
    left_inv := fun p => by
      refine Prod.ext ?_ ?_
      · ext i
        dsimp
        rw [dif_pos i.2]
      · ext j
        dsimp
        have hnot : ¬ (k + j.1 < k) := by omega
        rw [dif_neg hnot]
        have hidx : (⟨k + j.1 - k, by omega⟩ : Fin (d - k)) = j := by
          ext
          dsimp
          omega
        change p.2.ofLp ⟨k + j.1 - k, by omega⟩ = p.2.ofLp j
        rw [hidx]
    right_inv := fun x => by
      ext idx
      dsimp
      split_ifs with h
      · rfl
      · have hidx : (⟨k + (idx.1 - k), by omega⟩ : Fin d) = idx := by
          ext
          dsimp
          omega
        change x.ofLp ⟨k + (idx.1 - k), by omega⟩ = x.ofLp idx
        rw [hidx]
  }
  let e_coord : Fin k ⊕ Fin (d - k) ≃ Fin d := {
    toFun := Sum.elim (fun i => ⟨i.1, by omega⟩) (fun j => ⟨k + j.1, by omega⟩)
    invFun := fun idx =>
      if h : idx.1 < k then Sum.inl ⟨idx.1, h⟩ else Sum.inr ⟨idx.1 - k, by omega⟩
    left_inv := fun s => by
      rcases s with i | j
      · dsimp
        rw [dif_pos i.2]
      · dsimp
        have hnot : ¬ (k + j.1 < k) := by omega
        rw [dif_neg hnot]
        congr 1
        ext
        dsimp
        omega
    right_inv := fun idx => by
      dsimp
      split_ifs with h
      · rfl
      · ext
        dsimp
        omega
  }
  let b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    ((b₁.prod b₂).reindex e_coord).map E_split
  have hlat_fwd : ∀ v ∈ lattice b,
      (E_split.symm v).1 ∈ lattice b₁ ∧ (E_split.symm v).2 ∈ lattice b₂ := by
    intro v hv
    unfold lattice at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨idx, rfl⟩
      have hsymm : E_split.symm (b idx) = (b₁.prod b₂) (e_coord.symm idx) := by
        simp [b]
      rw [hsymm]
      rcases e_coord.symm idx with i | j
      · rw [b₁.prod_apply_inl_fst, b₁.prod_apply_inl_snd]
        exact ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.zero_mem _⟩
      · rw [b₁.prod_apply_inr_fst, b₁.prod_apply_inr_snd]
        exact ⟨Submodule.zero_mem _, Submodule.subset_span ⟨j, rfl⟩⟩
    · rw [map_zero]
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · intro x y _ _ hx hy
      rw [map_add]
      exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
    · intro n x _ hx
      rw [map_zsmul]
      exact ⟨Submodule.smul_mem _ n hx.1, Submodule.smul_mem _ n hx.2⟩
  have hinl : ∀ u ∈ lattice b₁, E_split (u, 0) ∈ lattice b := by
    intro u hu
    unfold lattice at hu ⊢
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩
      have hbi : b (e_coord (Sum.inl i)) = E_split (b₁ i, 0) := by
        have hpair : (b₁.prod b₂) (Sum.inl i) = (b₁ i, 0) :=
          Prod.ext (b₁.prod_apply_inl_fst b₂ i) (b₁.prod_apply_inl_snd b₂ i)
        simp [b, hpair]
      rw [← hbi]
      exact Submodule.subset_span ⟨e_coord (Sum.inl i), rfl⟩
    · have h0 : ((0 : EuclideanSpace ℝ (Fin k)), (0 : EuclideanSpace ℝ (Fin (d - k)))) = 0 :=
        rfl
      rw [h0, map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have hadd : (x + y, (0 : EuclideanSpace ℝ (Fin (d - k)))) = (x, 0) + (y, 0) := by
        ext <;> simp
      rw [hadd, map_add]
      exact Submodule.add_mem _ hx hy
    · intro n x _ hx
      have hsmul : (n • x, (0 : EuclideanSpace ℝ (Fin (d - k)))) = n • (x, 0) := by
        ext <;> simp
      rw [hsmul, map_zsmul]
      exact Submodule.smul_mem _ n hx
  have hinr : ∀ w ∈ lattice b₂, E_split (0, w) ∈ lattice b := by
    intro w hw
    unfold lattice at hw ⊢
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩
      have hbj : b (e_coord (Sum.inr j)) = E_split (0, b₂ j) := by
        have hpair : (b₁.prod b₂) (Sum.inr j) = (0, b₂ j) :=
          Prod.ext (b₁.prod_apply_inr_fst b₂ j) (b₁.prod_apply_inr_snd b₂ j)
        simp [b, hpair]
      rw [← hbj]
      exact Submodule.subset_span ⟨e_coord (Sum.inr j), rfl⟩
    · have h0 : ((0 : EuclideanSpace ℝ (Fin k)), (0 : EuclideanSpace ℝ (Fin (d - k)))) = 0 :=
        rfl
      rw [h0, map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have hadd : ((0 : EuclideanSpace ℝ (Fin k)), x + y) = (0, x) + (0, y) := by
        ext <;> simp
      rw [hadd, map_add]
      exact Submodule.add_mem _ hx hy
    · intro n x _ hx
      have hsmul : ((0 : EuclideanSpace ℝ (Fin k)), n • x) = n • (0, x) := by
        ext <;> simp
      rw [hsmul, map_zsmul]
      exact Submodule.smul_mem _ n hx
  have hpyth : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖y‖ ^ 2 = ‖(E_split.symm y).1‖ ^ 2 + ‖(E_split.symm y).2‖ ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← e_coord.sum_comp (fun idx : Fin d => ‖y.ofLp idx‖ ^ 2), Fintype.sum_sum_type]
    rfl
  refine ⟨b, ?_⟩
  ext x
  constructor
  · rintro ⟨hx₁, hx₂⟩ v hv
    obtain ⟨hv₁, hv₂⟩ := hlat_fwd v hv
    have h1 : ‖(E_split.symm x).1‖ ^ 2 ≤ ‖(E_split.symm x).1 - (E_split.symm v).1‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hx₁ _ hv₁)
    have h2 : ‖(E_split.symm x).2‖ ^ 2 ≤ ‖(E_split.symm x).2 - (E_split.symm v).2‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hx₂ _ hv₂)
    rw [← sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x - v)), hpyth x, hpyth (x - v)]
    have hsub₁ : (E_split.symm (x - v)).1 = (E_split.symm x).1 - (E_split.symm v).1 := by
      rw [map_sub]
      rfl
    have hsub₂ : (E_split.symm (x - v)).2 = (E_split.symm x).2 - (E_split.symm v).2 := by
      rw [map_sub]
      rfl
    rw [hsub₁, hsub₂]
    exact add_le_add h1 h2
  · intro hx
    refine ⟨fun v₁ hv₁ => ?_, fun v₂ hv₂ => ?_⟩
    · have hv : E_split (v₁, 0) ∈ lattice b := hinl v₁ hv₁
      have hle : ‖x‖ ^ 2 ≤ ‖x - E_split (v₁, 0)‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hx _ hv)
      rw [hpyth x, hpyth (x - E_split (v₁, 0))] at hle
      have hsub₁ : (E_split.symm (x - E_split (v₁, 0))).1 = (E_split.symm x).1 - v₁ := by
        rw [map_sub, E_split.symm_apply_apply]
        rfl
      have hsub₂ : (E_split.symm (x - E_split (v₁, 0))).2 = (E_split.symm x).2 := by
        rw [map_sub, E_split.symm_apply_apply]
        change (E_split.symm x).2 - 0 = (E_split.symm x).2
        exact sub_zero _
      rw [hsub₁, hsub₂] at hle
      have hle₁ : ‖(E_split.symm x).1‖ ^ 2 ≤ ‖(E_split.symm x).1 - v₁‖ ^ 2 := by linarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle₁
    · have hv : E_split (0, v₂) ∈ lattice b := hinr v₂ hv₂
      have hle : ‖x‖ ^ 2 ≤ ‖x - E_split (0, v₂)‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hx _ hv)
      rw [hpyth x, hpyth (x - E_split (0, v₂))] at hle
      have hsub₁ : (E_split.symm (x - E_split (0, v₂))).1 = (E_split.symm x).1 := by
        rw [map_sub, E_split.symm_apply_apply]
        change (E_split.symm x).1 - 0 = (E_split.symm x).1
        exact sub_zero _
      have hsub₂ : (E_split.symm (x - E_split (0, v₂))).2 = (E_split.symm x).2 - v₂ := by
        rw [map_sub, E_split.symm_apply_apply]
        rfl
      rw [hsub₁, hsub₂] at hle
      have hle₂ : ‖(E_split.symm x).2‖ ^ 2 ≤ ‖(E_split.symm x).2 - v₂‖ ^ 2 := by linarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle₂

end VoronoiProductProof

theorem OMA.solution : OMA.R_wp_in_parallelohedron_R1_H2_R1.H1 := by
  rintro d _ P ⟨k, hk, T, b₁, b₂, rfl⟩
  obtain ⟨b, hb⟩ := voronoi_product_eq_voronoiCell hk b₁ b₂
  refine ⟨T.symm, b, ?_⟩
  have hcancel : T.symm ''
      (T '' {x : EuclideanSpace ℝ (Fin d) |
        WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩) ∈
          OMA.S_wp_in_parallelohedron.voronoiCell b₁ ∧
        WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩) ∈
          OMA.S_wp_in_parallelohedron.voronoiCell b₂}) =
      {x : EuclideanSpace ℝ (Fin d) |
        WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩) ∈
          OMA.S_wp_in_parallelohedron.voronoiCell b₁ ∧
        WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩) ∈
          OMA.S_wp_in_parallelohedron.voronoiCell b₂} := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      have hzx : z = x := by simpa using congrArg T h
      rwa [← hzx]
    · intro hx
      exact ⟨T x, ⟨x, hx, rfl⟩, T.symm_apply_apply x⟩
  rw [hcancel, hb]
