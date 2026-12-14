import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2
import Mathlib

/-!
# Freedman's almost smooth case: compactify a punctured sphere that is homeomorphic to `ℝ⁴`

Reduction PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R2.H2.R1
of the step `R1.H1.R2.H2`: a topological homotopy four-sphere `M` whose complement of a point `p`
is homeomorphic to a smooth four-manifold `X` is homeomorphic to `S⁴`.

This is the route of Freedman (J. Differential Geom. 17 (1982), proof of Theorem 1.6 from
Theorem 1.2). The hypotheses separate the classical algebraic topology from the
four-dimensional input:
* H1 (Poincaré duality): a topological homotopy four-sphere is compact. A connected noncompact
  four-manifold has vanishing fourth homology, while `S⁴` does not.
* H2 (Seifert–van Kampen, Mayer–Vietoris, Hurewicz, Whitehead): the complement of a point in a
  topological homotopy four-sphere is contractible.
* H3 (Freedman, Theorem 1.2): a smooth, second countable, contractible four-manifold that is
  simply connected at infinity is homeomorphic to `ℝ⁴`. Here "simply connected at infinity" says:
  for every compact `K` there is a compact `L ⊇ K` such that every loop in the complement of `L`
  is null-homotopic in the complement of `K`.

`main` supplies the rest, which needs no four-dimensional topology:
* compactness of `M` makes `M`, hence `X`, second countable;
* the complement of a point in a compact four-manifold is simply connected at infinity: a
  compact `K` misses a small chart ball around `p`, and every loop in the punctured ball is
  null-homotopic in the punctured ball, which deformation retracts to the three-sphere. The proof
  that the three-sphere is simply connected is the proof of the merged reduction
  smooth_dimension_four.R1.H1.R1 for the four-sphere (itself adapted from the merged proof of
  dimension_four.R1.H2), with the ambient dimension changed from five to four;
* `M` is the one-point compactification of `M \ {p} ≃ₜ ℝ⁴`, and the one-point compactification
  of `ℝ⁴` is `S⁴`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1

open Metric Filter Set Polynomial Topology
open scoped Manifold ContDiff ContinuousMap unitInterval Topology

/-- Poincaré duality input: a topological homotopy four-sphere is compact. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M],
    (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) → CompactSpace M

/-- Homological input: the complement of any point of a topological homotopy four-sphere is
contractible. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M],
    (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) → ∀ p : M, ContractibleSpace ↥({p}ᶜ : Set M)

/-- Freedman's Theorem 1.2: a smooth, second countable, contractible four-manifold that is
simply connected at infinity is homeomorphic to `ℝ⁴`. -/
def H3 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [ContractibleSpace X],
    (∀ K : Set X, IsCompact K → ∃ (L : Set X) (hLK : Lᶜ ⊆ Kᶜ), IsCompact L ∧
      ∀ (x : ↥Lᶜ) (γ : Path x x), (γ.map (continuous_inclusion hLK)).Homotopic (Path.refl _)) →
    Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin 4))

-- The three-sphere is simply connected.

lemma radial_mem (y : EuclideanSpace ℝ (Fin 4)) (hy : y ≠ 0) :
    ‖y‖⁻¹ • y ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  change dist (‖y‖⁻¹ • y) 0 = 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ hn.ne']

lemma radial_fixed (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖(x : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (x : EuclideanSpace ℝ (Fin 4)) = x := by
  rw [norm_eq_of_mem_sphere x, inv_one, one_smul]

lemma radial_continuous :
    ContinuousOn (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) := by
  exact (continuous_norm.continuousOn.inv₀
    (fun _ hy => norm_ne_zero_iff.2 (by simpa using hy))).smul continuous_id.continuousOn

lemma bernstein_coord (n : ℕ) (f : C(I, EuclideanSpace ℝ (Fin 4))) :
    ∃ P : ℝ[X], ∀ t : I, P.eval (t : ℝ) = bernsteinApproximation n f t 0 := by
  let l : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine ⟨∑ k : Fin (n + 1), C (l (f (bernstein.z k))) *
    bernsteinPolynomial ℝ n k, fun t => ?_⟩
  change _ = l (bernsteinApproximation n f t)
  rw [bernsteinApproximation.apply, map_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  simp [bernstein, Polynomial.toContinuousMapOn, Polynomial.toContinuousMap, mul_comm]

lemma radial_ratio (u : EuclideanSpace ℝ (Fin 4)) (hu : u ≠ 0) :
    (‖u‖⁻¹ • u) 2 / (‖u‖⁻¹ • u) 1 = u 2 / u 1 := by
  change ((‖u‖ : ℝ)⁻¹ * u 2) / ((‖u‖ : ℝ)⁻¹ * u 1) = _
  exact mul_div_mul_left _ _ (inv_ne_zero (norm_ne_zero_iff.2 hu))

lemma omits_point (g : C(I, EuclideanSpace ℝ (Fin 4))) (hn : ∀ t, g t ≠ 0)
    (P : ℝ[X]) (hP : ∀ t : I, P.eval (t : ℝ) = g t 0) :
    ∃ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ t : I,
      ‖g t‖⁻¹ • g t ≠ (y : EuclideanSpace ℝ (Fin 4)) := by
  classical
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  by_cases h : P = 0
  · let w : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i => if i = 0 then 1 else 0)
    have hw0 : w 0 = 1 := by simp [w]
    have hw : w ≠ 0 := by
      intro he
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) he
      simp only [hw0] at h0
      norm_num at h0
    refine ⟨⟨‖w‖⁻¹ • w, radial_mem w hw⟩, fun t he => ?_⟩
    have h0 : g t 0 = 0 := by simp [← hP t, h]
    have he0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) he
    change ‖g t‖⁻¹ * g t 0 = ‖w‖⁻¹ * w 0 at he0
    have hp : 0 < (‖w‖ : ℝ)⁻¹ := inv_pos.2 (norm_pos_iff.2 hw)
    rw [h0, mul_zero, hw0, mul_one] at he0
    exact hp.ne' he0.symm
  · have ht : Set.Finite {t : I | P.eval (t : ℝ) = 0} :=
      (Polynomial.finite_setOfPred_isRoot h).preimage Subtype.val_injective.injOn
    let ratio (t : I) := g t 2 / g t 1
    obtain ⟨r, hr⟩ := (ht.image ratio).exists_notMem
    let w : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 (fun i => if i = 1 then 1 else if i = 2 then r else 0)
    have hw0 : w 0 = 0 := by simp [w, h01, h02]
    have hw1 : w 1 = 1 := by simp [w]
    have hw2 : w 2 = r := by simp [w, h12.symm]
    have hw : w ≠ 0 := by
      intro he
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) he
      simp only [hw1] at h1
      norm_num at h1
    refine ⟨⟨‖w‖⁻¹ • w, radial_mem w hw⟩, fun t he => ?_⟩
    have he0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) he
    change ‖g t‖⁻¹ * g t 0 = ‖w‖⁻¹ * w 0 at he0
    have ht0 : P.eval (t : ℝ) = 0 := by
      rw [hP]
      rw [hw0, mul_zero] at he0
      exact (mul_eq_zero.1 he0).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hn t)))
    have heR := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2 / x 1) he
    simp only at heR
    rw [radial_ratio _ (hn t), radial_ratio w hw, hw1, hw2] at heR
    change ratio t = r / 1 at heR
    exact hr ⟨t, ht0, by simpa using heR⟩

lemma homotopic_omitting {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (p : Path x x) :
    ∃ q : Path x x, p.Homotopic q ∧
      ∃ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ t : I, q t ≠ y := by
  let f : C(I, EuclideanSpace ℝ (Fin 4)) :=
    ⟨fun t => (p t : EuclideanSpace ℝ (Fin 4)), continuous_subtype_val.comp p.continuous⟩
  have hnear : ∀ᶠ n in atTop, dist (bernsteinApproximation n f) f < 1 :=
    (Metric.tendsto_nhds.1 (bernsteinApproximation_uniform f)) 1 zero_lt_one
  obtain ⟨m', hm⟩ := eventually_atTop.1 hnear
  let n := m' + 1
  let g := bernsteinApproximation n f
  have hclose (t : I) : dist (g t) (f t) < 1 :=
    (ContinuousMap.dist_apply_le_dist t).trans_lt (hm n (Nat.le_succ m'))
  have g_zero : g 0 = (x : EuclideanSpace ℝ (Fin 4)) := by simp [g, f, p.source]
  have g_one : g 1 = (x : EuclideanSpace ℝ (Fin 4)) := by
    rw [show g 1 = f 1 from bernsteinApproximation.apply_one (by simp [n]) f]
    exact congrArg Subtype.val p.target
  let B (u : I × I) : EuclideanSpace ℝ (Fin 4) := f u.2 + (u.1 : ℝ) • (g u.2 - f u.2)
  have B_cont : Continuous B := by unfold B; fun_prop
  have B_ne (u : I × I) : B u ≠ 0 := by
    intro h
    have hneg : (u.1 : ℝ) • (g u.2 - f u.2) = -(f u.2) :=
      eq_neg_of_add_eq_zero_right h
    have hnorm : ‖(u.1 : ℝ) • (g u.2 - f u.2)‖ = 1 := by
      rw [hneg, norm_neg]
      exact norm_eq_of_mem_sphere (p u.2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg u.1.2.1, ← dist_eq_norm] at hnorm
    nlinarith [u.1.2.2, dist_nonneg (x := g u.2) (y := f u.2), hclose u.2]
  have g_ne (t : I) : g t ≠ 0 := by
    simpa [B] using B_ne (1, t)
  have g_radial_cont : Continuous (fun t => ‖g t‖⁻¹ • g t) :=
    radial_continuous.comp_continuous g.continuous (fun t => by simpa using g_ne t)
  let q : Path x x :=
    { toFun := fun t => ⟨‖g t‖⁻¹ • g t, radial_mem _ (g_ne t)⟩
      continuous_toFun := g_radial_cont.subtype_mk _
      source' := Subtype.ext (by simp [g_zero])
      target' := Subtype.ext (by simp [g_one]) }
  have B_radial_cont : Continuous (fun u => ‖B u‖⁻¹ • B u) :=
    radial_continuous.comp_continuous B_cont (fun u => by simpa using B_ne u)
  refine ⟨q, ⟨{
    toFun := fun u => ⟨‖B u‖⁻¹ • B u, radial_mem _ (B_ne u)⟩
    continuous_toFun := B_radial_cont.subtype_mk _
    map_zero_left := fun t => Subtype.ext (by simp [B, f])
    map_one_left := fun t => Subtype.ext (by simp [B, q])
    prop' := ?_ }⟩, ?_⟩
  · intro t u hu
    have h := (show u = 0 ∨ u = 1 by simpa using hu)
    rcases h with rfl | rfl
    · apply Subtype.ext
      simp [B, f, g_zero, p.source]
    · apply Subtype.ext
      simp [B, f, g_one, p.target]
  · obtain ⟨P, hP⟩ := bernstein_coord n f
    obtain ⟨y, hy⟩ := omits_point g g_ne P hP
    exact ⟨y, fun t he => hy t (congrArg Subtype.val he)⟩

lemma punctured_simplyConnected (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    SimplyConnectedSpace ↥(({y} : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ) := by
  let e := stereographic (norm_eq_of_mem_sphere y)
  have hs : e.source = ({y} : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ :=
    stereographic_source (norm_eq_of_mem_sphere y)
  have ht : e.target = Set.univ := stereographic_target (norm_eq_of_mem_sphere y)
  let h := (Homeomorph.setCongr hs.symm).trans
    (e.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr ht).trans (Homeomorph.Set.univ _)))
  have : SimplyConnectedSpace ↥((ℝ ∙ (y : EuclideanSpace ℝ (Fin 4)))ᗮ) :=
    SimplyConnectedSpace.ofContractible _
  exact h.toHomotopyEquiv.simplyConnectedSpace

theorem sphere_simplyConnected :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_cast) (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one), ?_⟩
  intro x p
  obtain ⟨q, hpq, y, hy⟩ := homotopic_omitting p
  have := punctured_simplyConnected y
  let x' : ↥(({y} : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ) :=
    ⟨x, by simpa [q.source] using hy 0⟩
  have hmem (t : I) : q t ∈ ({y} : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ := by
    simpa using hy t
  let q' : Path x' x' :=
    { toFun := fun t => ⟨q t, hmem t⟩
      continuous_toFun := q.continuous.subtype_mk hmem
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic q' (Path.refl x')
  let incl : C(↥(({y} : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ),
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨Subtype.val, continuous_subtype_val⟩
  have hq : q'.map incl.continuous = q := by ext t; rfl
  have hr : (Path.refl x').map incl.continuous = Path.refl x := by ext t; rfl
  refine hpq.trans ⟨?_⟩
  simpa only [hq, hr] using H.map incl

-- A punctured ball in `ℝ⁴` is simply connected.

lemma norm_half_smul {r : ℝ} (hr : 0 < r) (u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖(r / 2) • (u : EuclideanSpace ℝ (Fin 4))‖ = r / 2 := by
  rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- The punctured ball deformation retracts onto a sphere of half the radius, so it is simply
connected. -/
lemma punctured_ball_simplyConnected (a : EuclideanSpace ℝ (Fin 4)) {r : ℝ} (hr : 0 < r) :
    SimplyConnectedSpace ↥(ball a r \ {a}) := by
  have := sphere_simplyConnected
  have hne (y : ↥(ball a r \ {a})) : (y : EuclideanSpace ℝ (Fin 4)) - a ≠ 0 :=
    sub_ne_zero.2 y.2.2
  have hnpos (y : ↥(ball a r \ {a})) : 0 < ‖(y : EuclideanSpace ℝ (Fin 4)) - a‖ :=
    norm_pos_iff.2 (hne y)
  have hlt (y : ↥(ball a r \ {a})) : ‖(y : EuclideanSpace ℝ (Fin 4)) - a‖ < r := by
    have h := y.2.1
    rwa [mem_ball, dist_eq_norm] at h
  have hg (u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      a + (r / 2) • (u : EuclideanSpace ℝ (Fin 4)) ∈ ball a r \ {a} := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_half_smul hr u]
      linarith
    · intro h
      have h' : (r / 2) • (u : EuclideanSpace ℝ (Fin 4)) = 0 := by
        simpa using (show a + (r / 2) • (u : EuclideanSpace ℝ (Fin 4)) = a + 0 by
          simpa using h)
      have := norm_half_smul hr u
      rw [h', norm_zero] at this
      linarith
  let f : C(↥(ball a r \ {a}), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun y => ⟨‖(y : EuclideanSpace ℝ (Fin 4)) - a‖⁻¹ • ((y : EuclideanSpace ℝ (Fin 4)) - a),
      radial_mem _ (hne y)⟩,
      (radial_continuous.comp_continuous (continuous_subtype_val.sub continuous_const)
        (fun y => by simpa using hne y)).subtype_mk _⟩
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ↥(ball a r \ {a})) :=
    ⟨fun u => ⟨a + (r / 2) • (u : EuclideanSpace ℝ (Fin 4)), hg u⟩, by fun_prop⟩
  -- the straight line from `g (f y)` to `y` stays on the ray from `a` through `y`
  let κ : I × ↥(ball a r \ {a}) → ℝ := fun z =>
    (1 - (z.1 : ℝ)) * (r / 2) / ‖(z.2 : EuclideanSpace ℝ (Fin 4)) - a‖ + z.1
  have hκ_cont : Continuous κ := by
    refine Continuous.add (Continuous.div (by fun_prop) (by fun_prop) ?_) (by fun_prop)
    intro z
    exact (hnpos z.2).ne'
  have hκ_pos (z : I × ↥(ball a r \ {a})) : 0 < κ z := by
    have h1 : 0 ≤ 1 - (z.1 : ℝ) := sub_nonneg.2 z.1.2.2
    have h0 : 0 ≤ (z.1 : ℝ) := z.1.2.1
    rcases eq_or_lt_of_le h1 with h | h
    · have : (z.1 : ℝ) = 1 := by linarith
      simp only [κ, this, sub_self, zero_mul, zero_div, zero_add, zero_lt_one]
    · have : 0 < (1 - (z.1 : ℝ)) * (r / 2) / ‖(z.2 : EuclideanSpace ℝ (Fin 4)) - a‖ :=
        div_pos (mul_pos h (by positivity)) (hnpos z.2)
      simp only [κ]
      linarith
  have hκ_norm (z : I × ↥(ball a r \ {a})) :
      ‖κ z • ((z.2 : EuclideanSpace ℝ (Fin 4)) - a)‖ =
        (1 - (z.1 : ℝ)) * (r / 2) + z.1 * ‖(z.2 : EuclideanSpace ℝ (Fin 4)) - a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hκ_pos z)]
    simp only [κ]
    field_simp [(hnpos z.2).ne']
  have hmem (z : I × ↥(ball a r \ {a})) :
      a + κ z • ((z.2 : EuclideanSpace ℝ (Fin 4)) - a) ∈ ball a r \ {a} := by
    have h1 : 0 ≤ 1 - (z.1 : ℝ) := sub_nonneg.2 z.1.2.2
    have h0 : 0 ≤ (z.1 : ℝ) := z.1.2.1
    have hl := hlt z.2
    have hp := hnpos z.2
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hκ_norm z]
      nlinarith
    · intro h
      have h' : κ z • ((z.2 : EuclideanSpace ℝ (Fin 4)) - a) = 0 := by
        simpa using (show a + κ z • ((z.2 : EuclideanSpace ℝ (Fin 4)) - a) = a + 0 by
          simpa using h)
      exact smul_ne_zero (hκ_pos z).ne' (hne z.2) h'
  have hgf : (g.comp f).Homotopic (ContinuousMap.id _) := by
    refine ⟨{
      toFun := fun z => ⟨a + κ z • ((z.2 : EuclideanSpace ℝ (Fin 4)) - a), hmem z⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_const.add (hκ_cont.smul
          ((continuous_subtype_val.comp continuous_snd).sub continuous_const))
      map_zero_left := fun y => ?_
      map_one_left := fun y => ?_ }⟩
    · apply Subtype.ext
      simp only [κ, Set.Icc.coe_zero, sub_zero, one_mul, add_zero, ContinuousMap.comp_apply]
      change a + (r / 2 / ‖(y : EuclideanSpace ℝ (Fin 4)) - a‖) •
          ((y : EuclideanSpace ℝ (Fin 4)) - a) =
        a + (r / 2) • (‖(y : EuclideanSpace ℝ (Fin 4)) - a‖⁻¹ •
          ((y : EuclideanSpace ℝ (Fin 4)) - a))
      rw [smul_smul, div_eq_mul_inv]
    · apply Subtype.ext
      simp only [κ, Set.Icc.coe_one, sub_self, zero_mul, zero_div, zero_add, one_smul,
        add_sub_cancel, ContinuousMap.id_apply]
  have hfg : (f.comp g).Homotopic (ContinuousMap.id _) := by
    have : f.comp g = ContinuousMap.id _ := by
      ext1 u
      apply Subtype.ext
      change ‖a + (r / 2) • (u : EuclideanSpace ℝ (Fin 4)) - a‖⁻¹ •
          (a + (r / 2) • (u : EuclideanSpace ℝ (Fin 4)) - a) = u
      rw [add_sub_cancel_left, norm_half_smul hr u, smul_smul,
        inv_mul_cancel₀ (by positivity), one_smul]
    rw [this]
  exact (ContinuousMap.HomotopyEquiv.mk f g hgf hfg).simplyConnectedSpace

-- The complement of a point in a compact four-manifold is simply connected at infinity.

/-- A loop that factors through a simply connected space is null-homotopic. -/
lemma homotopic_refl_of_factor {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [SimplyConnectedSpace B] (Φ : C(A, B)) (Ψ : C(B, C)) (ρ : C(A, C))
    (hρ : ∀ z, Ψ (Φ z) = ρ z) {x : A} (γ : Path x x) :
    (γ.map ρ.continuous).Homotopic (Path.refl (ρ x)) := by
  have h : Ψ.comp Φ = ρ := ContinuousMap.ext hρ
  subst h
  exact (SimplyConnectedSpace.paths_homotopic (γ.map Φ.continuous) (Path.refl (Φ x))).map Ψ

lemma simplyConnected_at_infinity (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] (p : M) (X : Type) [TopologicalSpace X]
    (e : X ≃ₜ ↥({p}ᶜ : Set M)) (K : Set X) (hK : IsCompact K) :
    ∃ (L : Set X) (hLK : Lᶜ ⊆ Kᶜ), IsCompact L ∧
      ∀ (x : ↥Lᶜ) (γ : Path x x), (γ.map (continuous_inclusion hLK)).Homotopic (Path.refl _) := by
  classical
  let j : X → M := fun x => ((e x : ↥({p}ᶜ : Set M)) : M)
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hjp (x : X) : j x ≠ p := (e x).2
  have hK' : IsCompact (j '' K) := hK.image hj.continuous
  have hpK' : p ∉ j '' K := by
    rintro ⟨x, -, hx⟩
    exact hjp x hx
  let c := chartAt (EuclideanSpace ℝ (Fin 4)) p
  have hpc : p ∈ c.source := mem_chart_source _ p
  have hN : c.source ∩ (j '' K)ᶜ ∈ 𝓝 p :=
    inter_mem (c.open_source.mem_nhds hpc) (hK'.isClosed.isOpen_compl.mem_nhds hpK')
  have hN' : c.target ∩ c.symm ⁻¹' (c.source ∩ (j '' K)ᶜ) ∈ 𝓝 (c p) := by
    refine inter_mem (c.open_target.mem_nhds (c.map_source hpc)) ?_
    apply (c.continuousAt_symm (c.map_source hpc)).preimage_mem_nhds
    rw [c.left_inv hpc]
    exact hN
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN'
  let V : Set M := c.source ∩ c ⁻¹' ball (c p) r
  have hVo : IsOpen V := c.isOpen_inter_preimage isOpen_ball
  have hpV : p ∈ V := ⟨hpc, mem_ball_self hr⟩
  have hVK (y : M) (hy : y ∈ V) : y ∉ j '' K := by
    have h := (hball hy.2).2.2
    rwa [c.left_inv hy.1] at h
  refine ⟨j ⁻¹' Vᶜ, ?_, ?_, ?_⟩
  · intro x hx hxK
    exact hVK (j x) (by simpa using hx) ⟨x, hxK, rfl⟩
  · refine (hj.isInducing.isCompact_preimage_iff ?_).2 hVo.isClosed_compl.isCompact
    intro y hy
    have hyp : y ≠ p := fun h => hy (h ▸ hpV)
    exact ⟨e.symm ⟨y, hyp⟩, by simp [j]⟩
  · intro x γ
    have hLV (z : ↥(j ⁻¹' Vᶜ)ᶜ) : j z.1 ∈ V := by simpa using z.2
    have hB (y : ↥(ball (c p) r \ {c p})) :
        (y : EuclideanSpace ℝ (Fin 4)) ∈ c.target ∧ c.symm y ∈ c.source ∧ c.symm y ∉ j '' K :=
      ⟨(hball y.2.1).1, (hball y.2.1).2.1, (hball y.2.1).2.2⟩
    have hBp (y : ↥(ball (c p) r \ {c p})) : c.symm y ∈ ({p}ᶜ : Set M) := by
      intro h
      apply y.2.2
      change (y : EuclideanSpace ℝ (Fin 4)) = c p
      rw [← c.right_inv (hB y).1]
      exact congrArg c h
    have hBK (y : ↥(ball (c p) r \ {c p})) : e.symm ⟨c.symm y, hBp y⟩ ∈ Kᶜ := by
      intro h
      apply (hB y).2.2
      exact ⟨_, h, by simp [j]⟩
    let Φ : C(↥(j ⁻¹' Vᶜ)ᶜ, ↥(ball (c p) r \ {c p})) :=
      ⟨fun z => ⟨c (j z.1), (hLV z).2, fun h => hjp z.1 (c.injOn (hLV z).1 hpc h)⟩,
        (c.continuousOn.comp_continuous (hj.continuous.comp continuous_subtype_val)
          (fun z => (hLV z).1)).subtype_mk _⟩
    let Ψ : C(↥(ball (c p) r \ {c p}), ↥Kᶜ) :=
      ⟨fun y => ⟨e.symm ⟨c.symm y, hBp y⟩, hBK y⟩,
        (e.symm.continuous.comp ((c.continuousOn_symm.comp_continuous continuous_subtype_val
          (fun y => (hB y).1)).subtype_mk _)).subtype_mk _⟩
    let ρ : C(↥(j ⁻¹' Vᶜ)ᶜ, ↥Kᶜ) := ⟨Set.inclusion _, continuous_inclusion (by
      intro x hx hxK
      exact hVK (j x) (by simpa using hx) ⟨x, hxK, rfl⟩)⟩
    have := punctured_ball_simplyConnected (c p) hr
    refine homotopic_refl_of_factor Φ Ψ ρ (fun z => ?_) γ
    apply Subtype.ext
    change e.symm ⟨c.symm (c (j z.1)), _⟩ = z.1
    simp only [c.left_inv (hLV z).1]
    exact e.symm_apply_apply z.1

theorem main : H1 → H2 → H3 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2.H2 := by
  intro compact contractible freedman X _ _ _ _ M _ _ _ p h e
  have : CompactSpace M := compact M h
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) M
  have : SecondCountableTopology X :=
    (IsEmbedding.subtypeVal.comp e.isEmbedding).secondCountableTopology
  have : ContractibleSpace ↥({p}ᶜ : Set M) := contractible M h p
  have : ContractibleSpace X := e.contractibleSpace
  obtain ⟨φ⟩ := freedman X (fun K hK => simplyConnected_at_infinity M p X e K hK)
  let ι : OnePoint ↥({p}ᶜ : Set M) ≃ₜ M :=
    OnePoint.equivOfIsEmbeddingOfRangeEq p Subtype.val IsEmbedding.subtypeVal Subtype.range_coe
  exact ⟨ι.symm.trans ((e.symm.trans φ).onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (by simp)))⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1
