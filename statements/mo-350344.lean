import Mathlib

/-!
# Gluing together mixed normed vector spaces with mixed topologies

Source: https://mathoverflow.net/questions/350344

Objects of the category `MixTop` (Saks spaces, Cooper 1975) are real normed vector spaces `X`
equipped with a locally convex topology `τ` coarser than the norm topology such that the closed
unit ball `Ball_1(X)` is `τ`-complete and `τ`-bounded. Morphisms are short linear maps
(`‖T x‖ ≤ ‖x‖`) whose restriction to `Ball_1(X)` is `τ`-continuous.

The mixed topology `γ[‖·‖, τ]` on `(X, ‖·‖, τ)` is the finest locally convex vector space
topology on `X` that coincides with `τ` on every closed norm ball `Ball_r(X)` (`r > 0`).

For a countable projective system `(X_n, π_m^n)` in `MixTop`, its projective limit
`projLim X_n` consists of norm-bounded compatible families `(x_n)` with sup-norm
`‖(x_n)‖ = sup_n ‖x_n‖`, auxiliary topology `τ_proj` induced by the projections `π_n`, and
mixed topology `γ[‖·‖, τ_proj]`.

Question (MO 350344): Suppose a countable projective system `(X_n, π_m^n)` in `MixTop`
satisfies the strict Mittag-Leffler condition on unit balls:
`π_m^n(Ball_1(X_n)) ⊆ closure(π_m^k(Ball_1(X_k)))` for all `m ≤ n ≤ k`,
and `U ⊆ projLim X_n` satisfies `closure(π_n(U)) = X_n` for all `n`.
Is `U` necessarily dense in `projLim X_n` (with respect to its mixed topology)?
-/

namespace OMA.S_mo_350344

/-- An object of `MixTop`: a real normed space equipped with a coarser locally convex
uniformity `u` making the closed unit ball complete and von Neumann bounded. -/
structure MixTopObj where
  X : Type
  [normed : NormedAddCommGroup X]
  [space : NormedSpace ℝ X]
  u : UniformSpace X
  topAdd : @IsTopologicalAddGroup X u.toTopologicalSpace _
  contSmul : @ContinuousSMul ℝ X _ _ u.toTopologicalSpace
  locConv : @LocallyConvexSpace ℝ X _ _ _ _ u.toTopologicalSpace
  norm_le_tau : (inferInstance : TopologicalSpace X) ≤ u.toTopologicalSpace
  ball_complete : @IsComplete X u (Metric.closedBall (0 : X) 1)
  ball_bounded : @Bornology.IsVonNBounded ℝ X _ _ _ u.toTopologicalSpace
    (Metric.closedBall (0 : X) 1)

instance MixTopObj.instNormedAddCommGroup (S : MixTopObj) : NormedAddCommGroup S.X := S.normed

instance MixTopObj.instNormedSpace (S : MixTopObj) : NormedSpace ℝ S.X := S.space

/-- The mixed topology `γ[‖·‖, τ]` on a real normed space `X` with auxiliary topology `τ`:
the finest locally convex vector space topology on `X` agreeing with `τ` on every closed
norm ball `Ball_r(X)` (`r > 0`). -/
def mixedTopology (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : TopologicalSpace X) : TopologicalSpace X :=
  sInf { t : TopologicalSpace X |
    @IsTopologicalAddGroup X t _ ∧
    @ContinuousSMul ℝ X _ _ t ∧
    @LocallyConvexSpace ℝ X _ _ _ _ t ∧
    ∀ r : ℝ, 0 < r →
      @instTopologicalSpaceSubtype X (· ∈ Metric.closedBall (0 : X) r) t =
      @instTopologicalSpaceSubtype X (· ∈ Metric.closedBall (0 : X) r) τ }

/-- A morphism in `MixTop`: a short linear map whose restriction to `Ball_1` is `τ`-continuous. -/
structure MixTopHom (S₁ S₂ : MixTopObj) where
  toLinearMap : S₁.X →ₗ[ℝ] S₂.X
  short : ∀ x : S₁.X, ‖toLinearMap x‖ ≤ ‖x‖
  cont_on_ball :
    @ContinuousOn S₁.X S₂.X S₁.u.toTopologicalSpace S₂.u.toTopologicalSpace
      toLinearMap (Metric.closedBall (0 : S₁.X) 1)

/-- A countable projective system `(X_n, π_m^n)` in `MixTop`. -/
structure CountableProjectiveSystem where
  obj : ℕ → MixTopObj
  map : ∀ {m n : ℕ}, m ≤ n → MixTopHom (obj n) (obj m)
  map_id : ∀ (n : ℕ) (x : (obj n).X), (map (le_refl n)).toLinearMap x = x
  map_comp : ∀ {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (x : (obj n).X),
    (map hkm).toLinearMap ((map hmn).toLinearMap x) = (map (hkm.trans hmn)).toLinearMap x

/-- The compatible norm-bounded sequences in `∏_n X_n` as a real subspace. -/
def projLimSubmodule (P : CountableProjectiveSystem) :
    Submodule ℝ (∀ n : ℕ, (P.obj n).X) where
  carrier :=
    { x | (∀ {m n : ℕ} (h : m ≤ n), (P.map h).toLinearMap (x n) = x m) ∧
      BddAbove (Set.range fun n : ℕ => ‖x n‖) }
  zero_mem' := ⟨fun _ => map_zero _, ⟨0, by rintro _ ⟨n, rfl⟩; simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx₁, Mx, hMx⟩ ⟨hy₁, My, hMy⟩
    refine ⟨fun h => by rw [Pi.add_apply, map_add, hx₁ h, hy₁ h]; rfl, Mx + My, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hMx ⟨n, rfl⟩) (hMy ⟨n, rfl⟩))
  smul_mem' := by
    rintro c x ⟨hx₁, Mx, hMx⟩
    refine ⟨fun h => by rw [Pi.smul_apply, map_smul, hx₁ h]; rfl, ‖c‖ * Mx, ?_⟩
    rintro _ ⟨n, rfl⟩
    change ‖c • x n‖ ≤ ‖c‖ * Mx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hMx ⟨n, rfl⟩) (norm_nonneg c)

/-- The underlying type of the projective limit `projLim X_n` in `MixTop`. -/
abbrev ProjLim (P : CountableProjectiveSystem) : Type := projLimSubmodule P

/-- The canonical projection `π_n : projLim X_n → X_n`. -/
def projLimMap (P : CountableProjectiveSystem) (n : ℕ) (x : ProjLim P) : (P.obj n).X :=
  x.1 n

noncomputable instance projLimNorm (P : CountableProjectiveSystem) : Norm (ProjLim P) where
  norm x := ⨆ n : ℕ, ‖x.1 n‖

noncomputable instance projLimNormedAddCommGroup (P : CountableProjectiveSystem) :
    NormedAddCommGroup (ProjLim P) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun x => le_trans (norm_nonneg (x.1 0)) (le_ciSup x.2.2 0)
      norm_smul := fun c x => by
        change (⨆ n : ℕ, ‖c • x.1 n‖) = ‖c‖ * (⨆ n : ℕ, ‖x.1 n‖)
        simp_rw [norm_smul]
        exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm
      norm_triangle := fun x y => by
        change (⨆ n : ℕ, ‖x.1 n + y.1 n‖) ≤ (⨆ n : ℕ, ‖x.1 n‖) + (⨆ n : ℕ, ‖y.1 n‖)
        apply ciSup_le
        intro n
        exact (norm_add_le _ _).trans (add_le_add (le_ciSup x.2.2 n) (le_ciSup y.2.2 n))
      norm_eq_zero_iff := fun x => by
        constructor
        · intro hx
          apply Subtype.ext
          funext n
          have hle : ‖x.1 n‖ ≤ ⨆ k : ℕ, ‖x.1 k‖ := le_ciSup x.2.2 n
          have h0 : ‖x.1 n‖ ≤ 0 := hle.trans_eq hx
          exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
        · intro hx
          subst hx
          change (⨆ n : ℕ, ‖(0 : (P.obj n).X)‖) = 0
          simp }

noncomputable instance projLimNormedSpace (P : CountableProjectiveSystem) :
    NormedSpace ℝ (ProjLim P) where
  norm_smul_le c x := by
    change (⨆ n : ℕ, ‖c • x.1 n‖) ≤ ‖c‖ * (⨆ n : ℕ, ‖x.1 n‖)
    apply ciSup_le
    intro n
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (le_ciSup x.2.2 n) (norm_nonneg c)

/-- The projective auxiliary topology `τ_proj` on `ProjLim P`, induced by all projections `π_n`. -/
def projLimTau (P : CountableProjectiveSystem) : TopologicalSpace (ProjLim P) :=
  ⨅ n : ℕ, TopologicalSpace.induced (projLimMap P n) (P.obj n).u.toTopologicalSpace

/-- The mixed topology on `ProjLim P`. -/
noncomputable def projLimMixedTopology (P : CountableProjectiveSystem) :
    TopologicalSpace (ProjLim P) :=
  mixedTopology (ProjLim P) (projLimTau P)

/-- Question of MO 350344: If a countable projective system in `MixTop` satisfies the strict
Mittag-Leffler condition on unit balls and `U ⊆ projLim X_n` has dense projection in every
`X_n`, must `U` be dense in `projLim X_n` with respect to its mixed topology? -/
theorem main :
    ∀ (P : CountableProjectiveSystem) (U : Set (ProjLim P)),
      (∀ (m n k : ℕ) (hmn : m ≤ n) (hmk : m ≤ k), n ≤ k →
        ((P.map hmn).toLinearMap '' Metric.closedBall (0 : (P.obj n).X) 1) ⊆
          @closure _ (P.obj m).u.toTopologicalSpace
            ((P.map hmk).toLinearMap '' Metric.closedBall (0 : (P.obj k).X) 1)) →
      (∀ n : ℕ, @Dense _ (P.obj n).u.toTopologicalSpace (projLimMap P n '' U)) →
      @Dense _ (projLimMixedTopology P) U := by
  sorry

end OMA.S_mo_350344
