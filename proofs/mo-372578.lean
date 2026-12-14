import OMAStatements.S_mo_372578
import Mathlib

namespace LabN
open OMA.S_mo_372578 Matrix LieAlgebra.SpecialLinear

/-- A trace zero matrix with square zero lies in the cone as soon as `2 ≤ n`. -/
theorem mem_cone_of_sq (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) (A : sl (Fin n) K)
    (h : A.val * A.val = 0) : A ∈ nilpotentCone n K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  show A.val ^ (2 + m) = 0
  rw [pow_add, pow_two, h, zero_mul]

/-- (N1) The off-diagonal matrix units lie in the span of the cone. -/
theorem single_mem (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) (i j : Fin n) (h : i ≠ j) (c : K) :
    LieAlgebra.SpecialLinear.single i j h c ∈ Submodule.span K (nilpotentCone n K) := by
  apply Submodule.subset_span
  apply mem_cone_of_sq K n hn
  rw [LieAlgebra.SpecialLinear.val_single]
  simp only [Matrix.single_mul_single_of_ne, ne_eq, h.symm, not_false_eq_true]

/-- (N2) The element `E_ii - E_jj + E_ij - E_ji` has square zero. -/
theorem mixed_mem (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) (i j : Fin n) (h : i ≠ j) :
    (LieAlgebra.SpecialLinear.singleSubSingle i j (1 : K)
      + LieAlgebra.SpecialLinear.single i j h (1 : K)
      - LieAlgebra.SpecialLinear.single j i h.symm (1 : K)) ∈
      Submodule.span K (nilpotentCone n K) := by
  apply Submodule.subset_span
  apply mem_cone_of_sq K n hn
  have hv : (LieAlgebra.SpecialLinear.singleSubSingle i j (1 : K)
      + LieAlgebra.SpecialLinear.single i j h (1 : K)
      - LieAlgebra.SpecialLinear.single j i h.symm (1 : K)).val
      = Matrix.single i i (1 : K) - Matrix.single j j (1 : K) + Matrix.single i j (1 : K)
        - Matrix.single j i (1 : K) := rfl
  rw [hv]
  simp only [mul_sub, sub_mul, mul_add, add_mul, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, ne_eq, h, h.symm, not_false_eq_true, mul_one]
  abel

/-- The diagonal differences lie in the span of the cone. -/
theorem ssub_mem (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) (i j : Fin n) (c : K) :
    LieAlgebra.SpecialLinear.singleSubSingle i j c ∈ Submodule.span K (nilpotentCone n K) := by
  by_cases h : i = j
  · subst h
    have h0 : LieAlgebra.SpecialLinear.singleSubSingle i i c = 0 := by
      apply Subtype.ext
      rw [LieAlgebra.SpecialLinear.val_singleSubSingle, sub_self]
      rfl
    rw [h0]
    exact Submodule.zero_mem _
  · have hM := mixed_mem K n hn i j h
    have h1 := single_mem K n hn i j h (1 : K)
    have h2 := single_mem K n hn j i (Ne.symm h) (1 : K)
    have e1 : LieAlgebra.SpecialLinear.singleSubSingle i j (1 : K)
        = (LieAlgebra.SpecialLinear.singleSubSingle i j (1 : K)
            + LieAlgebra.SpecialLinear.single i j h (1 : K)
            - LieAlgebra.SpecialLinear.single j i (Ne.symm h) (1 : K))
          - LieAlgebra.SpecialLinear.single i j h (1 : K)
          + LieAlgebra.SpecialLinear.single j i (Ne.symm h) (1 : K) := by abel
    have h3 : LieAlgebra.SpecialLinear.singleSubSingle i j (1 : K)
        ∈ Submodule.span K (nilpotentCone n K) := by
      rw [e1]
      exact Submodule.add_mem _ (Submodule.sub_mem _ hM h1) h2
    have e2 : LieAlgebra.SpecialLinear.singleSubSingle i j c
        = c • LieAlgebra.SpecialLinear.singleSubSingle i j (1 : K) := by
      rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
    rw [e2]
    exact Submodule.smul_mem _ c h3

/-- The matrices `X` for which `X - (trace X) E_00` is the value of an element of the span. -/
def Good (K : Type) [Field K] (n : ℕ) (i0 : Fin n) (X : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ T : sl (Fin n) K, T ∈ Submodule.span K (nilpotentCone n K) ∧
    T.val = X - Matrix.single i0 i0 (Matrix.trace X)

theorem good_zero (K : Type) [Field K] (n : ℕ) (i0 : Fin n) : Good K n i0 0 := by
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  rw [Matrix.trace_zero, Matrix.single_zero, sub_zero]
  rfl

theorem good_add (K : Type) [Field K] (n : ℕ) (i0 : Fin n) (X Y : Matrix (Fin n) (Fin n) K)
    (hX : Good K n i0 X) (hY : Good K n i0 Y) : Good K n i0 (X + Y) := by
  obtain ⟨T, hT, hTv⟩ := hX
  obtain ⟨U, hU, hUv⟩ := hY
  refine ⟨T + U, Submodule.add_mem _ hT hU, ?_⟩
  have hv : (T + U).val = T.val + U.val := rfl
  rw [hv, hTv, hUv, Matrix.trace_add, Matrix.single_add]
  abel

theorem good_single (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) (i0 i j : Fin n) (c : K) :
    Good K n i0 (Matrix.single i j c) := by
  by_cases h : i = j
  · subst h
    refine ⟨LieAlgebra.SpecialLinear.singleSubSingle i i0 c, ssub_mem K n hn i i0 c, ?_⟩
    rw [LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.trace_single_eq_same]
  · refine ⟨LieAlgebra.SpecialLinear.single i j h c, single_mem K n hn i j h c, ?_⟩
    rw [LieAlgebra.SpecialLinear.val_single, Matrix.trace_single_eq_of_ne i j c h,
      Matrix.single_zero, sub_zero]

theorem good_all (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) (i0 : Fin n)
    (X : Matrix (Fin n) (Fin n) K) : Good K n i0 X := by
  rw [Matrix.matrix_eq_sum_single X]
  apply Finset.sum_induction _ (Good K n i0) (good_add K n i0) (good_zero K n i0)
  intro i _
  apply Finset.sum_induction _ (Good K n i0) (good_add K n i0) (good_zero K n i0)
  intro j _
  exact good_single K n hn i0 i j (X i j)

/-- (N3) The nilpotent cone spans the trace zero matrices. -/
theorem span :
    ∀ (K : Type) [Field K] (n : ℕ), 2 ≤ n → Submodule.span K (nilpotentCone n K) = ⊤ := by
  intro K _ n hn
  rw [eq_top_iff]
  intro A _
  obtain ⟨T, hT, hTv⟩ := good_all K n hn ⟨0, by omega⟩ A.val
  have htr : Matrix.trace A.val = 0 := LinearMap.mem_ker.mp A.property
  have hTA : T = A := by
    apply Subtype.ext
    rw [hTv, htr, Matrix.single_zero, sub_zero]
  rw [← hTA]
  exact hT

end LabN

namespace LabL
open OMA.S_mo_372578 Matrix LieAlgebra.SpecialLinear

theorem full :
    ∀ (K : Type) [Field K] (n : ℕ), Submodule.span K (nilpotentCone n K) = ⊤ →
      ∀ (Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K),
        (∀ A ∈ nilpotentCone n K, ∀ B ∈ nilpotentCone n K, Φ ⁅A, B⁆ = ⁅Φ A, Φ B⁆) →
        ∀ A B : sl (Fin n) K, Φ ⁅A, B⁆ = ⁅Φ A, Φ B⁆ := by
  intro K _ n hspan Φ h
  have h1 : ∀ B ∈ nilpotentCone n K, ∀ A : sl (Fin n) K, Φ ⁅A, B⁆ = ⁅Φ A, Φ B⁆ := by
    intro B hB A
    have hA : A ∈ Submodule.span K (nilpotentCone n K) := by
      rw [hspan]; exact Submodule.mem_top
    induction hA using Submodule.span_induction with
    | mem x hx => exact h x hx B hB
    | zero => rw [zero_lie, map_zero, zero_lie]
    | add x y _ _ hx hy => rw [add_lie, map_add, hx, hy, map_add, add_lie]
    | smul c x _ hx => rw [smul_lie, map_smul, hx, map_smul, smul_lie]
  intro A B
  have hB : B ∈ Submodule.span K (nilpotentCone n K) := by
    rw [hspan]; exact Submodule.mem_top
  induction hB using Submodule.span_induction with
  | mem x hx => exact h1 x hx A
  | zero => rw [lie_zero, map_zero, lie_zero]
  | add x y _ _ hx hy => rw [lie_add, map_add, hx, hy, map_add, lie_add]
  | smul c x _ hx => rw [lie_smul, map_smul, hx, map_smul, lie_smul]

theorem ext :
    ∀ (K : Type) [Field K] (n : ℕ) (Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K),
      (∀ A B : sl (Fin n) K, Φ ⁅A, B⁆ = ⁅Φ A, Φ B⁆) →
      ∃ Ψ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K, ∀ A, Ψ A = Φ A := by
  intro K _ n Φ h
  exact ⟨{ Φ with map_lie' := fun {x y} => h x y }, fun A => rfl⟩

theorem sec_ext {X U K : Type} [Field K] {r : ℕ} {E : VectorBundleCocycle X U r K}
    (a b : End0Section E) (h : ∀ i x, a.sec i x = b.sec i x) : a = b := by
  cases a with
  | mk sa ca =>
    cases b with
    | mk sb cb =>
      have hs : sa = sb := by
        funext i x
        exact h i x
      subst hs
      rfl

def fwd {X U K : Type} [Field K] {r : ℕ} (E E' : VectorBundleCocycle X U r K)
    (Φ : U → X → (sl (Fin r) K ≃ₗ[K] sl (Fin r) K))
    (hc : ∀ i j x (A : sl (Fin r) K),
      (Φ i x (conjSl (E.g i j x) A)).val =
        (E'.g i j x).val * (Φ j x A).val * (E'.g i j x)⁻¹.val)
    (s : End0Section E) : End0Section E' where
  sec := fun i x => Φ i x (s.sec i x)
  compat := fun i j x => by
    have h1 : s.sec i x = conjSl (E.g i j x) (s.sec j x) := Subtype.ext (s.compat i j x)
    have h2 := hc i j x (s.sec j x)
    rw [← h1] at h2
    exact h2

def bwd {X U K : Type} [Field K] {r : ℕ} (E E' : VectorBundleCocycle X U r K)
    (Φ : U → X → (sl (Fin r) K ≃ₗ[K] sl (Fin r) K))
    (hc : ∀ i j x (A : sl (Fin r) K),
      (Φ i x (conjSl (E.g i j x) A)).val =
        (E'.g i j x).val * (Φ j x A).val * (E'.g i j x)⁻¹.val)
    (t : End0Section E') : End0Section E where
  sec := fun i x => (Φ i x).symm (t.sec i x)
  compat := fun i j x => by
    have h2 := hc i j x ((Φ j x).symm (t.sec j x))
    rw [LinearEquiv.apply_symm_apply] at h2
    have h3 : Φ i x (conjSl (E.g i j x) ((Φ j x).symm (t.sec j x))) = t.sec i x :=
      Subtype.ext (h2.trans (t.compat i j x).symm)
    have h4 : (Φ i x).symm (t.sec i x) = conjSl (E.g i j x) ((Φ j x).symm (t.sec j x)) := by
      rw [← h3, LinearEquiv.symm_apply_apply]
    exact congrArg Subtype.val h4

theorem bundle :
    ∀ (X U K : Type) [Field K] (r : ℕ) (E E' : VectorBundleCocycle X U r K)
      (Φ : U → X → (sl (Fin r) K ≃ₗ[K] sl (Fin r) K)),
      (∀ i j x (A : sl (Fin r) K),
        (Φ i x (conjSl (E.g i j x) A)).val =
          (E'.g i j x).val * (Φ j x A).val * (E'.g i j x)⁻¹.val) →
      (∀ i x, ∀ A B : sl (Fin r) K, Φ i x ⁅A, B⁆ = ⁅Φ i x A, Φ i x B⁆) →
      ∃ Ψ : End0Section E ≃ₗ⁅K⁆ End0Section E',
        ∀ s i x, (Ψ s).sec i x = Φ i x (s.sec i x) := by
  intro X U K _ r E E' Φ hc hb
  exact ⟨{ toFun := fwd E E' Φ hc
           map_add' := fun a b => sec_ext _ _ (fun i x => (Φ i x).map_add _ _)
           map_smul' := fun c a => sec_ext _ _ (fun i x => (Φ i x).map_smul c _)
           map_lie' := fun {a b} => sec_ext _ _ (fun i x => hb i x _ _)
           invFun := bwd E E' Φ hc
           left_inv := fun a => sec_ext _ _ (fun i x => (Φ i x).symm_apply_apply _)
           right_inv := fun a => sec_ext _ _ (fun i x => (Φ i x).apply_symm_apply _) },
    fun s i x => rfl⟩
end LabL

namespace LabF
open OMA.S_mo_372578 Matrix LieAlgebra.SpecialLinear

/-- The member `k` of the flag of a basis of `K^n` has dimension `k`. -/
theorem finrank_flag {K : Type} [Field K] {n : ℕ}
    (b : Module.Basis (Fin n) K (Fin n → K)) (k : Fin (n + 1)) :
    Module.finrank K (b.flag k) = k.val := by
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have h : b.flag k = Submodule.span K (Set.range (fun j : Fin k.val => b (Fin.castLE hk j))) := by
    unfold Module.Basis.flag
    congr 1
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' : i.val < k.val := hi
      exact ⟨⟨i.val, hi'⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      have hj : (Fin.castLE hk j).castSucc < k := j.isLt
      exact ⟨Fin.castLE hk j, hj, rfl⟩
  rw [h]
  exact (finrank_span_eq_card (b.linearIndependent.comp _ (Fin.castLE_injective hk))).trans
    (Fintype.card_fin _)

/-- Every nonzero vector of `K^(m+1)` is the first vector of a basis indexed by `Fin (m+1)`. -/
theorem exists_basis_first {K : Type} [Field K] {m : ℕ} (v : Fin (m + 1) → K) (hv : v ≠ 0) :
    ∃ b : Module.Basis (Fin (m + 1)) K (Fin (m + 1) → K), b 0 = v := by
  classical
  have hs : LinearIndepOn K id ({v} : Set (Fin (m + 1) → K)) :=
    (linearIndepOn_singleton_iff K).mpr hv
  have hfin : Finite (hs.extend (Set.subset_univ _)) :=
    Module.Finite.finite_basis (Module.Basis.extend hs)
  have hft : Fintype (hs.extend (Set.subset_univ _)) := Fintype.ofFinite _
  have hcard : Fintype.card (hs.extend (Set.subset_univ _)) = m + 1 := by
    rw [← Module.finrank_eq_card_basis (Module.Basis.extend hs), Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  let v0 : hs.extend (Set.subset_univ _) :=
    ⟨v, Module.Basis.subset_extend hs (Set.mem_singleton v)⟩
  refine ⟨(Module.Basis.extend hs).reindex (e.trans (Equiv.swap (e v0) 0)), ?_⟩
  have h0 : (e.trans (Equiv.swap (e v0) 0)).symm 0 = v0 := by
    rw [Equiv.symm_apply_eq, Equiv.trans_apply, Equiv.swap_apply_left]
  rw [Module.Basis.reindex_apply, h0, Module.Basis.extend_apply_self]

/-- If `A` stabilizes every complete flag, every nonzero vector is an eigenvector. -/
theorem eigen_of_stab {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (h : ∀ F : CompleteFlag (m + 1) K, StabilizesFlag A F) (v : Fin (m + 1) → K) (hv : v ≠ 0) :
    ∃ c : K, c • v = A *ᵥ v := by
  obtain ⟨b, hb⟩ := exists_basis_first v hv
  have hmem : b 0 ∈ b.flag (Fin.succ 0) := b.self_mem_flag (Fin.castSucc_lt_succ)
  have h1 : A *ᵥ b 0 ∈ b.flag (Fin.succ 0) :=
    h ⟨b.flag, b.flag_mono, finrank_flag b⟩ (Fin.succ 0) (b 0) hmem
  rw [b.flag_succ, Fin.castSucc_zero, b.flag_zero, sup_bot_eq, hb] at h1
  exact Submodule.mem_span_singleton.mp h1

theorem scalar :
    ∀ (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      (∀ F : CompleteFlag n K, StabilizesFlag A F) ↔ ∃ c : K, A = c • (1 : Matrix (Fin n) (Fin n) K) := by
  intro K _ n A
  constructor
  · intro h
    cases n with
    | zero => exact ⟨0, Subsingleton.elim _ _⟩
    | succ m =>
      have key : ∀ v : Fin (m + 1) → K, ¬ LinearIndependent K ![v, (Matrix.toLin' A) v] := by
        intro v
        by_cases hv : v = 0
        · rw [linearIndependent_fin2]
          intro hh
          exact hh.2 0 ((zero_smul K _).trans hv.symm)
        · obtain ⟨c, hc⟩ := eigen_of_stab A h v hv
          rw [LinearIndependent.pair_iff' hv]
          intro hh
          exact hh c (by rw [Matrix.toLin'_apply]; exact hc)
      obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent key
      refine ⟨a, ?_⟩
      have h2 := congrArg LinearMap.toMatrix' ha
      rw [LinearMap.toMatrix'_toLin'] at h2
      rw [h2, map_smul, LinearMap.toMatrix'_one]
  · rintro ⟨c, rfl⟩ F k v hv
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    exact Submodule.smul_mem _ c hv

end LabF

namespace LabG
open OMA.S_mo_372578 Matrix LieAlgebra.SpecialLinear

theorem conj_mul_conj {n : ℕ} {K : Type} [Field K] (g : Matrix.GeneralLinearGroup (Fin n) K)
    (A B : Matrix (Fin n) (Fin n) K) :
    (g.val * A * g⁻¹.val) * (g.val * B * g⁻¹.val) = g.val * (A * B) * g⁻¹.val := by
  have hinv : g⁻¹.val * g.val = 1 := Units.inv_mul g
  calc (g.val * A * g⁻¹.val) * (g.val * B * g⁻¹.val)
      = g.val * A * (g⁻¹.val * g.val) * B * g⁻¹.val := by simp only [Matrix.mul_assoc]
    _ = g.val * (A * B) * g⁻¹.val := by
        rw [hinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem conj_pow_val {n : ℕ} {K : Type} [Field K] (g : Matrix.GeneralLinearGroup (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (m : ℕ) :
    (g.val * A * g⁻¹.val) ^ m = g.val * A ^ m * g⁻¹.val := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one]
    exact (Units.mul_inv g).symm
  | succ m ih =>
    rw [pow_succ, ih, conj_mul_conj, pow_succ]

theorem conj_add {n : ℕ} {K : Type} [Field K] (g : Matrix.GeneralLinearGroup (Fin n) K)
    (A B : sl (Fin n) K) : conjSl g (A + B) = conjSl g A + conjSl g B := by
  apply Subtype.ext
  change g.val * (A.val + B.val) * g⁻¹.val
    = g.val * A.val * g⁻¹.val + g.val * B.val * g⁻¹.val
  rw [Matrix.mul_add, Matrix.add_mul]

theorem conj_smul {n : ℕ} {K : Type} [Field K] (g : Matrix.GeneralLinearGroup (Fin n) K)
    (c : K) (A : sl (Fin n) K) : conjSl g (c • A) = c • conjSl g A := by
  apply Subtype.ext
  change g.val * (c • A.val) * g⁻¹.val = c • (g.val * A.val * g⁻¹.val)
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem conj_lie {n : ℕ} {K : Type} [Field K] (g : Matrix.GeneralLinearGroup (Fin n) K)
    (A B : sl (Fin n) K) : conjSl g ⁅A, B⁆ = ⁅conjSl g A, conjSl g B⁆ := by
  apply Subtype.ext
  change g.val * (A.val * B.val - B.val * A.val) * g⁻¹.val
    = (g.val * A.val * g⁻¹.val) * (g.val * B.val * g⁻¹.val)
      - (g.val * B.val * g⁻¹.val) * (g.val * A.val * g⁻¹.val)
  rw [conj_mul_conj, conj_mul_conj, Matrix.mul_sub, Matrix.sub_mul]

theorem conj_inv_conj {n : ℕ} {K : Type} [Field K] (g : Matrix.GeneralLinearGroup (Fin n) K)
    (A : sl (Fin n) K) : conjSl g⁻¹ (conjSl g A) = A := by
  apply Subtype.ext
  have hinv : g⁻¹.val * g.val = 1 := Units.inv_mul g
  change g⁻¹.val * (g.val * A.val * g⁻¹.val) * (g⁻¹)⁻¹.val = A.val
  rw [inv_inv]
  calc g⁻¹.val * (g.val * A.val * g⁻¹.val) * g.val
      = (g⁻¹.val * g.val) * A.val * (g⁻¹.val * g.val) := by simp only [Matrix.mul_assoc]
    _ = A.val := by rw [hinv, Matrix.one_mul, Matrix.mul_one]

theorem conj_conj_inv {n : ℕ} {K : Type} [Field K] (g : Matrix.GeneralLinearGroup (Fin n) K)
    (A : sl (Fin n) K) : conjSl g (conjSl g⁻¹ A) = A := by
  have h := conj_inv_conj g⁻¹ A
  rw [inv_inv] at h
  exact h

theorem adg :
    ∀ (K : Type) [Field K] (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) K),
      ∃ Ad_g : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K,
        (∀ A, (Ad_g A).val = g.val * A.val * g⁻¹.val) ∧
        (∀ A ∈ nilpotentCone n K, Ad_g A ∈ nilpotentCone n K) := by
  intro K _ n g
  refine ⟨{ toFun := conjSl g
            map_add' := conj_add g
            map_smul' := conj_smul g
            map_lie' := fun {A B} => conj_lie g A B
            invFun := conjSl g⁻¹
            left_inv := conj_inv_conj g
            right_inv := conj_conj_inv g }, fun A => rfl, ?_⟩
  intro A hA
  have hA' : A.val ^ n = 0 := hA
  change (g.val * A.val * g⁻¹.val) ^ n = 0
  rw [conj_pow_val, hA', Matrix.mul_zero, Matrix.zero_mul]

theorem faithful :
    (∀ (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      (∀ F : CompleteFlag n K, StabilizesFlag A F) ↔ ∃ c : K, A = c • (1 : Matrix (Fin n) (Fin n) K)) →
    ∀ (K : Type) [Field K] (n : ℕ), (n : K) ≠ 0 →
      ∀ A : sl (Fin n) K, (∀ F : CompleteFlag n K, StabilizesFlag A.val F) → A = 0 := by
  intro hS K _ n hn A hA
  obtain ⟨c, hc⟩ := (hS K n A.val).mp hA
  have htr : Matrix.trace A.val = 0 := LinearMap.mem_ker.mp A.property
  rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp htr with h | h
    · exact h
    · exact absurd h hn
  apply Subtype.ext
  rw [hc, hc0, zero_smul]
  rfl

theorem zmod2 :
    ∃ A : sl (Fin 2) (ZMod 2), A ≠ 0 ∧ ∀ F : CompleteFlag 2 (ZMod 2), StabilizesFlag A.val F := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈ sl (Fin 2) (ZMod 2) := by
    change Matrix.trace (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0
    rw [Matrix.trace_one, Fintype.card_fin]
    decide
  refine ⟨⟨1, h1⟩, ?_, ?_⟩
  · intro h
    have h2 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := congrArg Subtype.val h
    have h3 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 = (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 :=
      congrFun (congrFun h2 0) 0
    rw [Matrix.one_apply_eq, Matrix.zero_apply] at h3
    exact one_ne_zero h3
  · intro F k v hv
    change (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVec v ∈ F.sub k
    rw [Matrix.one_mulVec]
    exact hv

end LabG

namespace LabT
open OMA.S_mo_372578 Matrix LieAlgebra.SpecialLinear

theorem negT_mem {K : Type} [Field K] {n : ℕ} (A : sl (Fin n) K) :
    -(A.val)ᵀ ∈ sl (Fin n) K := by
  have h : Matrix.trace A.val = 0 := LinearMap.mem_ker.mp A.property
  change Matrix.trace (-(A.val)ᵀ) = 0
  rw [Matrix.trace_neg, Matrix.trace_transpose, h, neg_zero]

def negT {K : Type} [Field K] {n : ℕ} (A : sl (Fin n) K) : sl (Fin n) K :=
  ⟨-(A.val)ᵀ, negT_mem A⟩

theorem negT_negT {K : Type} [Field K] {n : ℕ} (A : sl (Fin n) K) :
    negT (negT A) = A := by
  apply Subtype.ext
  change -((-(A.val)ᵀ)ᵀ) = A.val
  rw [Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]

theorem negT_add {K : Type} [Field K] {n : ℕ} (A B : sl (Fin n) K) :
    negT (A + B) = negT A + negT B := by
  apply Subtype.ext
  change -((A.val + B.val)ᵀ) = -(A.val)ᵀ + -(B.val)ᵀ
  rw [Matrix.transpose_add, neg_add]

theorem negT_smul {K : Type} [Field K] {n : ℕ} (c : K) (A : sl (Fin n) K) :
    negT (c • A) = c • negT A := by
  apply Subtype.ext
  change -((c • A.val)ᵀ) = c • -(A.val)ᵀ
  rw [Matrix.transpose_smul, smul_neg]

theorem negT_lie {K : Type} [Field K] {n : ℕ} (A B : sl (Fin n) K) :
    negT ⁅A, B⁆ = ⁅negT A, negT B⁆ := by
  apply Subtype.ext
  change -((A.val * B.val - B.val * A.val)ᵀ) =
    (-(A.val)ᵀ) * (-(B.val)ᵀ) - (-(B.val)ᵀ) * (-(A.val)ᵀ)
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, neg_mul_neg,
    neg_mul_neg, neg_sub]

def tauEquiv (K : Type) [Field K] (n : ℕ) : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K :=
  { toFun := negT
    map_add' := negT_add
    map_smul' := negT_smul
    map_lie' := fun {A B} => negT_lie A B
    invFun := negT
    left_inv := negT_negT
    right_inv := negT_negT }

theorem tauEquiv_val (K : Type) [Field K] (n : ℕ) (A : sl (Fin n) K) :
    (tauEquiv K n A).val = -(A.val)ᵀ := rfl

theorem tau :
    ∀ (K : Type) [Field K] (n : ℕ),
      ∃ τ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K,
        (∀ A, (τ A).val = -(A.val)ᵀ) ∧
        (∀ A ∈ nilpotentCone n K, τ A ∈ nilpotentCone n K) ∧
        (∀ (A : sl (Fin n) K) (F : CompleteFlag n K), StabilizesFlag A.val F →
          ∀ k w, (∀ v ∈ F.sub k, dotProduct w v = 0) →
            ∀ v ∈ F.sub k, dotProduct ((τ A).val.mulVec w) v = 0) := by
  intro K _ n
  refine ⟨tauEquiv K n, fun A => tauEquiv_val K n A, ?_, ?_⟩
  · intro A hA
    have h0 : A.val ^ n = 0 := hA
    change (tauEquiv K n A).val ^ n = 0
    rw [tauEquiv_val, neg_pow, ← Matrix.transpose_pow, h0, Matrix.transpose_zero, mul_zero]
  · intro A F hA k w hw v hv
    have h1 : dotProduct w (A.val.mulVec v) = 0 := hw _ (hA k v hv)
    rw [tauEquiv_val, Matrix.neg_mulVec, neg_dotProduct, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, h1, neg_zero]

theorem entry0 : (![(1 : ℚ), 1, -2] : Fin 3 → ℚ) 0 = 1 := rfl

theorem entry1 : (![(1 : ℚ), 1, -2] : Fin 3 → ℚ) 1 = 1 := rfl

theorem entry2 : (![(1 : ℚ), 1, -2] : Fin 3 → ℚ) 2 = -2 := rfl

theorem diag112_mem :
    Matrix.diagonal ![(1 : ℚ), 1, -2] ∈ sl (Fin 3) ℚ := by
  change Matrix.trace (Matrix.diagonal ![(1 : ℚ), 1, -2]) = 0
  rw [Matrix.trace_diagonal, Fin.sum_univ_three, entry0, entry1, entry2]
  norm_num

theorem outer :
    ¬ ∃ g : Matrix.GeneralLinearGroup (Fin 3) ℚ,
      ∀ A : sl (Fin 3) ℚ, -(A.val)ᵀ = g.val * A.val * g⁻¹.val := by
  rintro ⟨g, hg⟩
  have h : -(Matrix.diagonal ![(1 : ℚ), 1, -2])ᵀ =
      g.val * Matrix.diagonal ![(1 : ℚ), 1, -2] * g⁻¹.val := hg ⟨_, diag112_mem⟩
  have hd := congrArg Matrix.det h
  rw [Matrix.det_units_conj, Matrix.det_neg, Matrix.det_transpose, Matrix.det_diagonal,
    Fin.prod_univ_three, Fintype.card_fin, entry0, entry1, entry2] at hd
  norm_num at hd

end LabT

namespace LabA
open OMA.S_mo_372578 Matrix LieAlgebra.SpecialLinear
theorem result : type_of% @OMA.S_mo_372578.main := by
  refine ⟨?_, ⟨LabF.scalar, LabG.faithful LabF.scalar, LabG.zmod2⟩, ?_, ⟨LabG.adg, LabT.tau, LabT.outer⟩⟩
  · intro K _ n hn
    exact ⟨LabN.span K n hn,
      fun Φ h => LabL.ext K n Φ (LabL.full K n (LabN.span K n hn) Φ h)⟩
  · intro X U K _ r hr E E' Φ hc hb
    exact LabL.bundle X U K r E E' Φ hc
      (fun i x => LabL.full K r (LabN.span K r hr) (Φ i x) (hb i x))
end LabA

theorem OMA.solution : type_of% @OMA.S_mo_372578.main := LabA.result
