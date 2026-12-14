import OMAStatements.S_mo_420960

open OMA.S_mo_420960
open scoped BigOperators

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_420960.main := by
  classical
  intro L _ _ _ θ hθ hK g hg n x y
  let P := tangentSpace θ
  let B : LinearMap.BilinForm ℝ L := - killingForm ℝ L
  let b := B.restrict P
  have hsym (u v : L) : B u v = B v u := by
    simp only [B, LinearMap.neg_apply, LieModule.traceForm_comm ℝ L L]
  have hinv (u v w : L) : B ⁅u,v⁆ w = B u ⁅v,w⁆ := by
    simp only [B, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply ℝ L L]
  have hpos (u : L) (hu : u ≠ 0) : 0 < B u u := by
    simpa [B] using neg_pos.mpr (hK u hu)
  have hnn (u : L) : 0 ≤ B u u := by
    by_cases hu : u = 0
    · simp [hu]
    · exact (hpos u hu).le
  have hbs (u v : P) : b u v = b v u := hsym _ _
  have hbp (u : P) (hu : u ≠ 0) : 0 < b u u :=
    hpos _ (fun h => hu (Subtype.ext h))
  have hb : b.Nondegenerate := by
    constructor
    · intro u hu
      by_contra h
      exact (ne_of_gt (hbp u h)) (hu u)
    · intro u hu
      by_contra h
      exact (ne_of_gt (hbp u h)) (hu u)
  let T : P →ₗ[ℝ] P := g.symmCompOfNondegenerate b hb
  have hT (u v : P) : b (T u) v = g u v :=
    g.symmCompOfNondegenerate_left_apply hb v u
  have hTs (u v : P) : b (T u) v = b u (T v) := by
    rw [hT, hbs u (T v), hT, hg.1]
  let J (a : L) (ha : θ a = a) (u : P) : P := isotropyAction θ a ha u
  have hj (a : L) (ha : θ a = a) (u : P) :
      (J a ha u : L) = ⁅a,(u:L)⁆ := rfl
  have hsk (a : L) (ha : θ a = a) (u v : P) :
      b (J a ha u) v = -b u (J a ha v) := by
    change B ⁅a,(u:L)⁆ (v:L) = -B (u:L) ⁅a,(v:L)⁆
    rw [← lie_skew a (u:L), map_neg, LinearMap.neg_apply, hinv]
  have hcomm (a : L) (ha : θ a = a) (u : P) :
      T (J a ha u) = J a ha (T u) := by
    apply sub_eq_zero.mp
    apply hb.1
    intro v
    have hh := hg.2.2 a ha u v
    change g (J a ha u) v + g u (J a ha v) = 0 at hh
    rw [map_sub, LinearMap.sub_apply, hT, hsk, hT]
    linarith
  let br (u v : P) : L := ⁅(u:L),(v:L)⁆
  have hfix (u v : P) : θ (br u v) = br u v := by
    have hu : θ (u:L) + (u:L) = 0 := u.property
    have hv : θ (v:L) + (v:L) = 0 := v.property
    simp only [br, LieEquiv.map_lie, eq_neg_of_add_eq_zero_left hu,
      eq_neg_of_add_eq_zero_left hv, neg_lie, lie_neg, neg_neg]
  have hbr (u v : P) (a : L) (ha : θ a = a) :
      B a (br u v) = b (J a ha u) v := (hinv a (u:L) (v:L)).symm
  have hbal (u v : P) : br (T u) v = br u (T v) := by
    let d := br (T u) v - br u (T v)
    have hd : θ d = d := by simp only [d, map_sub, hfix]
    have hh : B d (br (T u) v) = B d (br u (T v)) := by
      rw [hbr _ _ d hd, hbr _ _ d hd, ← hcomm, hTs]
    have hz : B d d = 0 := by
      change B d (br (T u) v - br u (T v)) = 0
      rw [map_sub, hh, sub_self]
    by_contra h
    exact (ne_of_gt (hpos d (sub_ne_zero.mpr h))) hz
  let R (u v w z : P) := B (br u v) (br w z)
  have hbi (u v w z : P) : R u v w z + R v w u z + R w u v z = 0 := by
    have hh := lie_jacobi (u:L) (v:L) (w:L)
    rw [← lie_skew (u:L) ⁅(v:L),(w:L)⁆, ← lie_skew (v:L) ⁅(w:L),(u:L)⁆,
      ← lie_skew (w:L) ⁅(u:L),(v:L)⁆] at hh
    have hk := congrArg (fun a : L => B a (z:L)) hh
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      map_zero, LinearMap.zero_apply] at hk
    rw [hinv ⁅(v:L),(w:L)⁆ (u:L) (z:L), hinv ⁅(w:L),(u:L)⁆ (v:L) (z:L),
      hinv ⁅(u:L),(v:L)⁆ (w:L) (z:L)] at hk
    dsimp [R, br]
    linarith
  have hmove (u v w z : P) : R (T u) v w z = R u v (T w) z := by
    have h1 := hbi (T u) v w z
    have h2 := hbi u (T v) w z
    have h3 := hbi u v (T w) z
    have h4 := hbi u v w (T z)
    dsimp [R] at *
    rw [← hbal w u] at h1
    rw [← hbal u v] at h2
    rw [← hbal v w] at h3
    rw [← hbal u z, ← hbal v z, ← hbal w z] at h4
    linarith
  letI core : InnerProductSpace.Core ℝ P :=
    { inner := fun u v => b u v
      conj_inner_symm := fun u v => by simpa using hbs v u
      re_inner_nonneg := fun u => hnn (u:L)
      add_left := fun u v w => by simp
      smul_left := fun u v r => by simp
      definite := fun u hu => by
        by_contra h
        exact (ne_of_gt (hbp u h)) hu }
  letI := core.toNormedAddCommGroup
  letI : NormedSpace ℝ P := InnerProductSpace.Core.toNormedSpace
  letI := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ P)
  have hs : T.IsSymmetric := hTs
  let m := Module.finrank ℝ P
  let e := hs.eigenvectorBasis (n := m) rfl
  let lam := hs.eigenvalues (n := m) rfl
  have he (k : Fin m) : T (e k) = lam k • e k := hs.apply_eigenvectorBasis rfl k
  have hl (k : Fin m) : 0 ≤ lam k := by
    have h := hT (e k) (e k)
    rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have hp := hg.2.1 (e k) (e.toBasis.ne_zero k)
    have hq := hbp (e k) (e.toBasis.ne_zero k)
    by_contra hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) hq.le)) (h ▸ hp)
  let A (k : Fin m) : L := ∑ i, e.repr (x i) k • br (e k) (y i)
  have hA : ∑ i, br (x i) (y i) = ∑ k, A k := by
    simp only [A]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    conv_lhs => rw [← e.sum_repr (x i)]
    simp only [br, Submodule.coe_sum, Submodule.coe_smul, sum_lie, smul_lie]
  have hAT : ∑ i, br (T (x i)) (y i) = ∑ k, lam k • A k := by
    simp only [A, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    conv_lhs => rw [← e.sum_repr (x i)]
    simp only [map_sum, map_smul, he, br, Submodule.coe_sum, Submodule.coe_smul,
      sum_lie, smul_lie, smul_smul, mul_comm]
  have ho (k l : Fin m) (hne : lam k ≠ lam l) : B (A k) (A l) = 0 := by
    simp only [A, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hh := hmove (e k) (y i) (e l) (y j)
    simp only [R, he, br, Submodule.coe_smul, smul_lie, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at hh
    have hz : B (br (e k) (y i)) (br (e l) (y j)) = 0 := by
      exact (mul_eq_zero.mp (show (lam k - lam l) * B (br (e k) (y i)) (br (e l) (y j)) = 0 by
        dsimp [br]; linarith)).resolve_left (sub_ne_zero.mpr hne)
    simp [hz]
  have hc (i j : Fin n) : curvaturePairing θ g (x i) (y i) (x j) (y j) =
      B (br (x i) (y i)) (br (T (x j)) (y j)) := by
    change -g (J (br (x i) (y i)) (hfix _ _) (y j)) (x j) = _
    rw [hbr _ _ _ (hfix _ _), ← hcomm, hT]
    have hh := hg.2.2 (br (x i) (y i)) (hfix _ _) (x j) (y j)
    rw [hg.1 (x j)] at hh
    linarith
  simp_rw [hc]
  have hsum : B (∑ i, br (x i) (y i)) (∑ j, br (T (x j)) (y j)) =
      ∑ i, ∑ j, B (br (x i) (y i)) (br (T (x j)) (y j)) := by
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
  rw [← hsum, hA, hAT]
  have hh := hnn (∑ k, Real.sqrt (lam k) • A k)
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum] at hh ⊢
  convert hh using 1
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : lam k = lam l
  · rw [h]
    rw [← mul_assoc, Real.mul_self_sqrt (hl l)]
  · simp [ho k l h]
