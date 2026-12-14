import OMAReductions.R_mo_377545_R2

/-!
# Homotopy groups of S⁰ and S¹

Credit: @bigdegenenergy

We prove `OMA.R_mo_377545_R2.H1`, giving the complete classical calculation of all positive-degree
homotopy groups of `S⁰` and `S¹`:
1. `π_{k+1}(S⁰, x)` is trivial for every `k : ℕ` and `x : S⁰`, since `S⁰` is finite (hence discrete)
   while the cube `I^{k+1}` is connected.
2. `π₁(S¹, x) ≃* Multiplicative ℤ` for every `x : S¹`, via the homeomorphism `S¹ ≃ₜ Circle` and
   Mathlib's universal covering `Circle.isAddQuotientCoveringMap_exp`.
3. `π_{k+1}(S¹, x)` is trivial for every `k ≥ 1` and `x : S¹`, by lifting generalized loops
   `I^{k+1} → Circle` along `Circle.exp : ℝ → Circle` to `ℝ`, observing that the lift is constant
   on the boundary `∂I^{k+1}` (since `k + 1 ≥ 2`), and contracting it linearly in `ℝ`.
-/

namespace OMA.P_mo_377545_R2_H1

open OMA.S_mo_377545
open scoped Topology unitInterval

/-! ### Part 1: Homotopy groups of `S⁰` -/

private lemma q0 (y : Sphere 0) :
    y.1 0 = 1 ∨ y.1 0 = -1 := by
  have hnorm : ‖y.1‖ = 1 := by
    have := y.2
    simp only [Metric.mem_sphere, dist_zero_right] at this
    exact this
  have hsq : |y.1 0| = 1 := by
    rw [EuclideanSpace.norm_eq] at hnorm
    simpa [Real.sqrt_sq_eq_abs] using hnorm
  exact (abs_eq (by positivity)).mp hsq

private lemma q1 : Finite (Sphere 0) := by
  refine Finite.of_injective (fun y : Sphere 0 => y.1 0 = 1) ?_
  intro u v huv
  dsimp only at huv
  have hu := q0 u
  have hv := q0 v
  have h0 : u.1 0 = v.1 0 := by
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact hu.trans hv.symm
    · exfalso
      have h1 : v.1 0 = 1 := huv ▸ hu
      linarith
    · exfalso
      have h1 : u.1 0 = 1 := huv.symm ▸ hv
      linarith
    · exact hu.trans hv.symm
  ext i
  fin_cases i
  exact h0

private lemma q2 (k : ℕ) (x : Sphere 0) :
    Subsingleton (HomotopyGroup.Pi (k + 1) (Sphere 0) x) := by
  have : Finite (Sphere 0) := q1
  have : DiscreteTopology (Sphere 0) := Finite.instDiscreteTopology
  have hsub : Subsingleton (GenLoop (Fin (k + 1)) (Sphere 0) x) := by
    refine ⟨fun f g => GenLoop.ext f g fun t => ?_⟩
    have hf : IsLocallyConstant f := (IsLocallyConstant.iff_continuous f).mpr f.1.continuous
    have hg : IsLocallyConstant g := (IsLocallyConstant.iff_continuous g).mpr g.1.continuous
    have ha0 : (fun _ : Fin (k + 1) => (0 : I)) ∈ Cube.boundary (Fin (k + 1)) :=
      ⟨0, Or.inl rfl⟩
    have hft : f t = f (fun _ => 0) := hf.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ t) (Set.mem_univ _)
    have hgt : g t = g (fun _ => 0) := hg.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ t) (Set.mem_univ _)
    rw [hft, hgt, GenLoop.boundary f _ ha0, GenLoop.boundary g _ ha0]
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.ind with
  | _ f =>
    induction b using Quotient.ind with
    | _ g =>
      rw [Subsingleton.elim f g]

/-! ### Homeomorphism `Sphere 1 ≃ₜ Circle` -/

private noncomputable def q3 (v : Sphere 1) : Circle :=
  ⟨⟨v.1 0, v.1 1⟩, by
    have hnorm : ‖v.1‖ = 1 := by
      have := v.2
      simp only [Metric.mem_sphere, dist_zero_right] at this
      exact this
    have hsum : (v.1 0) ^ 2 + (v.1 1) ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq] at hnorm
      have hsq : Real.sqrt ((v.1 0) ^ 2 + (v.1 1) ^ 2) = 1 := by
        simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hnorm
      have h0 : 0 ≤ (v.1 0) ^ 2 + (v.1 1) ^ 2 := by positivity
      calc
        (v.1 0) ^ 2 + (v.1 1) ^ 2 = (Real.sqrt ((v.1 0) ^ 2 + (v.1 1) ^ 2)) ^ 2 :=
          (Real.sq_sqrt h0).symm
        _ = 1 ^ 2 := by rw [hsq]
        _ = 1 := one_pow 2
    change (⟨v.1 0, v.1 1⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_apply]
    have : v.1 0 * v.1 0 + v.1 1 * v.1 1 = 1 := by
      simpa [sq] using hsum
    simp [this]⟩

private noncomputable def q4 (z : Circle) : Sphere 1 :=
  ⟨WithLp.toLp 2 ![z.1.re, z.1.im], by
    have hz : ‖(z : ℂ)‖ = 1 := by
      have hz' : (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := z.2
      exact mem_sphere_zero_iff_norm.mp hz'
    have hsq : z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
      have hns : Complex.normSq (z : ℂ) = 1 := by
        have h0 : 0 ≤ Complex.normSq (z : ℂ) := Complex.normSq_nonneg _
        rw [Complex.norm_def] at hz
        calc
          Complex.normSq (z : ℂ) = (Real.sqrt (Complex.normSq (z : ℂ))) ^ 2 :=
            (Real.sq_sqrt h0).symm
          _ = 1 ^ 2 := by rw [hz]
          _ = 1 := one_pow 2
      rw [Complex.normSq_apply] at hns
      simpa [sq] using hns
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖(WithLp.toLp 2 ![z.1.re, z.1.im]) i‖ ^ 2 = 1 := by
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
    rw [hsum, Real.sqrt_one]⟩

private noncomputable def q5 : Sphere 1 ≃ₜ Circle where
  toFun := q3
  invFun := q4
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv z := by
    ext
    rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h0 : Continuous fun v : Sphere 1 => v.1 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    have h1 : Continuous fun v : Sphere 1 => v.1 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    have hc : Continuous fun v : Sphere 1 => Complex.equivRealProdCLM.symm (v.1 0, v.1 1) :=
      Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1)
    convert hc using 1
    ext v
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val

/-! ### Part 2: `π₁(S¹, x) ≃* Multiplicative ℤ` -/

private noncomputable def q6 {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) where
  toFun := FundamentalGroup.map ⟨e, e.continuous⟩ x
  invFun := FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x)
  left_inv p := by
    induction p using Path.Homotopic.Quotient.ind with
    | _ γ =>
      rw [FundamentalGroup.map_apply, FundamentalGroup.mapOfEq_apply,
        ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast]
      congr 1
      ext t
      exact e.symm_apply_apply (γ t)
  right_inv p := by
    induction p using Path.Homotopic.Quotient.ind with
    | _ γ =>
      rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply,
        ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
        ← Path.Homotopic.Quotient.mk_map]
      congr 1
      ext t
      exact e.apply_symm_apply (γ t)
  map_mul' := (FundamentalGroup.map ⟨e, e.continuous⟩ x).map_mul

private def q7 (M : Type*) [CommMonoid M] : Mᵐᵒᵖ ≃* M where
  toFun := MulOpposite.unop
  invFun := MulOpposite.op
  left_inv := MulOpposite.op_unop
  right_inv := MulOpposite.unop_op
  map_mul' x y := by simp [mul_comm]

private noncomputable def q8 :
    AddSubgroup.zmultiples (2 * Real.pi) ≃+ ℤ :=
  let f : ℤ →+ AddSubgroup.zmultiples (2 * Real.pi) :=
    { toFun := fun n => ⟨n • (2 * Real.pi), AddSubgroup.zsmul_mem_zmultiples _ n⟩
      map_zero' := by ext; simp
      map_add' := fun m n => by ext; simp [add_mul] }
  (AddEquiv.ofBijective f
    ⟨fun m n h => by
      have h' : (m : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by
        simpa [f, zsmul_eq_mul] using congrArg Subtype.val h
      exact_mod_cast mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h',
     fun ⟨x, hx⟩ => by
      rcases AddSubgroup.mem_zmultiples_iff.mp hx with ⟨n, rfl⟩
      exact ⟨n, rfl⟩⟩).symm

private lemma q9 (x : Sphere 1) :
    Nonempty (HomotopyGroup.Pi 1 (Sphere 1) x ≃* Multiplicative ℤ) := by
  let y : Circle := q5 x
  let e1 : HomotopyGroup.Pi 1 (Sphere 1) x ≃* FundamentalGroup (Sphere 1) x :=
    HomotopyGroup.pi1MulEquivFundamentalGroup
  let e2 : FundamentalGroup (Sphere 1) x ≃* FundamentalGroup Circle y :=
    q6 q5 x
  let e3 : FundamentalGroup Circle y ≃*
      (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ :=
    Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
      ⟨Complex.arg y, Circle.exp_arg y⟩
  let e4 : (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ ≃*
      Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) :=
    q7 _
  let e5 : Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) ≃* Multiplicative ℤ :=
    AddEquiv.toMultiplicative q8
  exact ⟨(((e1.trans e2).trans e3).trans e4).trans e5⟩

/-! ### Part 3: `π_{k+1}(S¹, x)` is trivial for `k ≥ 1` -/

private lemma q10 (N : Type*) : ContractibleSpace (N → I) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨fun _ => 0, ⟨{
    toFun := fun p i => unitInterval.symm p.1 * p.2 i
    continuous_toFun := continuous_pi fun i =>
      (unitInterval.continuous_symm.comp continuous_fst).mul
        ((continuous_apply i).comp continuous_snd)
    map_zero_left := fun x => by
      ext i
      simp
    map_one_left := fun x => by
      ext i
      simp
  }⟩⟩

private lemma q11 (φ : C(I, ℝ)) {y : Circle}
    (hφ : ∀ s : I, Circle.exp (φ s) = y) :
    φ 1 = φ 0 := by
  have h0 : (ContinuousMap.const I y) 0 = Circle.exp (φ 0) := (hφ 0).symm
  have h1 : φ = Circle.isCoveringMap_exp.liftPath (ContinuousMap.const I y) (φ 0) h0 := by
    rw [Circle.isCoveringMap_exp.eq_liftPath_iff']
    refine ⟨?_, rfl⟩
    funext s
    exact hφ s
  have h2 : ContinuousMap.const I (φ 0) =
      Circle.isCoveringMap_exp.liftPath (ContinuousMap.const I y) (φ 0) h0 := by
    rw [Circle.isCoveringMap_exp.eq_liftPath_iff']
    refine ⟨?_, rfl⟩
    funext s
    exact hφ 0
  have heq : φ = ContinuousMap.const I (φ 0) := h1.trans h2.symm
  exact congrArg (fun f : C(I, ℝ) => f 1) heq

private lemma q12 {k : ℕ} (hk : 1 ≤ k) {y : Circle}
    (g : GenLoop (Fin (k + 1)) Circle y) :
    GenLoop.Homotopic g GenLoop.const := by
  let N := Fin (k + 1)
  have : ContractibleSpace (N → I) := q10 N
  have : SimplyConnectedSpace (N → I) := SimplyConnectedSpace.ofContractible (N → I)
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (N → I) := inferInstance
  let a0 : N → I := fun _ => 0
  have ha0 : a0 ∈ Cube.boundary N := ⟨0, Or.inl rfl⟩
  let t0 : ℝ := Complex.arg y
  have ht0 : Circle.exp t0 = g.1 a0 := by
    rw [GenLoop.coe_coe, GenLoop.boundary g a0 ha0]
    exact Circle.exp_arg y
  obtain ⟨F, ⟨hFa0, hFcomp⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g.1 a0 t0 ht0
  have hFcomp_apply : ∀ z : N → I, Circle.exp (F z) = g z := fun z =>
    congrFun hFcomp z
  have hF_bdry : ∀ z ∈ Cube.boundary N, F z = t0 := by
    intro z hz
    rcases hz with ⟨i, hi⟩
    have hj_ex : ∃ j : N, j ≠ i := by
      by_cases h0 : (0 : N) = i
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro h
        have hval : (1 : ℕ) = 0 := by
          have := congrArg Fin.val (h.trans h0.symm)
          simp at this
        omega
      · exact ⟨0, h0⟩
    rcases hj_ex with ⟨j, hji⟩
    let w : N → I := fun l => if l = i then z i else 0
    let γ1 : C(I, N → I) :=
      { toFun := fun s l => if l = i then z i else s * z l
        continuous_toFun := continuous_pi fun l => by
          by_cases hli : l = i
          · simp [hli]
            exact continuous_const
          · simp [hli]
            exact continuous_id.mul continuous_const }
    have hγ1_bdry : ∀ s : I, γ1 s ∈ Cube.boundary N := fun s =>
      ⟨i, by simpa [γ1] using hi⟩
    have h1 : F (γ1 1) = F (γ1 0) :=
      q11 (F.comp γ1) fun s => by
        dsimp
        rw [hFcomp_apply, GenLoop.boundary g _ (hγ1_bdry s)]
    have hγ1_1 : γ1 1 = z := by
      ext l
      by_cases hli : l = i <;> simp [γ1, hli]
    have hγ1_0 : γ1 0 = w := by
      ext l
      by_cases hli : l = i <;> simp [γ1, w, hli]
    let γ2 : C(I, N → I) :=
      { toFun := fun s l => if l = i then s * z i else 0
        continuous_toFun := continuous_pi fun l => by
          by_cases hli : l = i
          · simp [hli]
            exact continuous_id.mul continuous_const
          · simp [hli]
            exact continuous_const }
    have hγ2_bdry : ∀ s : I, γ2 s ∈ Cube.boundary N := fun s =>
      ⟨j, Or.inl (by simp [γ2, hji])⟩
    have h2 : F (γ2 1) = F (γ2 0) :=
      q11 (F.comp γ2) fun s => by
        dsimp
        rw [hFcomp_apply, GenLoop.boundary g _ (hγ2_bdry s)]
    have hγ2_1 : γ2 1 = w := by
      ext l
      by_cases hli : l = i <;> simp [γ2, w, hli]
    have hγ2_0 : γ2 0 = a0 := by
      ext l
      by_cases hli : l = i <;> simp [γ2, a0, hli]
    calc
      F z = F (γ1 1) := by rw [hγ1_1]
      _ = F (γ1 0) := h1
      _ = F w := by rw [hγ1_0]
      _ = F (γ2 1) := by rw [hγ2_1]
      _ = F (γ2 0) := h2
      _ = F a0 := by rw [hγ2_0]
      _ = t0 := hFa0
  refine ⟨{
    toFun := fun p => Circle.exp ((1 - (p.1 : ℝ)) * F p.2 + (p.1 : ℝ) * t0)
    continuous_toFun := by
      refine Circle.exp.continuous.comp ?_
      have hfst : Continuous fun p : I × (N → I) => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have hsnd : Continuous fun p : I × (N → I) => F p.2 :=
        F.continuous.comp continuous_snd
      exact ((continuous_const.sub hfst).mul hsnd).add (hfst.mul continuous_const)
    map_zero_left := fun z => by
      simp [hFcomp_apply]
    map_one_left := fun z => by
      simp [t0, Circle.exp_arg, GenLoop.const_apply]
    prop' := fun s z hz => by
      dsimp
      have hFz : F z = t0 := hF_bdry z hz
      rw [hFz]
      have hlin : (1 - (s : ℝ)) * t0 + (s : ℝ) * t0 = t0 := by ring
      rw [hlin]
      simpa [t0, Circle.exp_arg] using (GenLoop.boundary g z hz).symm
  }⟩

private lemma q13 (k : ℕ) (x : Sphere 1) (hk : 1 ≤ k) :
    Subsingleton (HomotopyGroup.Pi (k + 1) (Sphere 1) x) := by
  let e := q5
  have hall : ∀ f : GenLoop (Fin (k + 1)) (Sphere 1) x, GenLoop.Homotopic f GenLoop.const := by
    intro f
    let g : GenLoop (Fin (k + 1)) Circle (e x) :=
      ⟨(⟨e, e.continuous⟩ : C(Sphere 1, Circle)).comp f.1, fun z hz => by
        change e (f z) = e x
        rw [GenLoop.boundary f z hz]⟩
    obtain ⟨H⟩ := q12 hk g
    refine ⟨{
      toFun := fun p => e.symm (H p)
      continuous_toFun := e.symm.continuous.comp H.continuous
      map_zero_left := fun z => by
        simp [g]
      map_one_left := fun z => by
        simp [GenLoop.const_apply]
      prop' := fun s z hz => by
        dsimp
        have hHz : H (s, z) = g z := H.prop' s z hz
        rw [hHz]
        exact e.symm_apply_apply (f z)
    }⟩
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.ind with
  | _ f =>
    induction b using Quotient.ind with
    | _ g =>
      exact Quotient.sound ((hall f).trans (hall g).symm)

end OMA.P_mo_377545_R2_H1

theorem OMA.solution : OMA.R_mo_377545_R2.H1 :=
  ⟨OMA.P_mo_377545_R2_H1.q2,
   OMA.P_mo_377545_R2_H1.q9,
   OMA.P_mo_377545_R2_H1.q13⟩
