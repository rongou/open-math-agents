import OMAStatements.S_mo_473306

noncomputable section
open Set Filter Topology
open scoped Topology lp
namespace OMA.S_mo_473306

section
def toggle (n : ℕ) (x : Bits) (i : ℕ) : Bool := if i = n then !(x i) else x i

theorem toggle_cont (n : ℕ) : Continuous (toggle n) := by
  apply continuous_pi
  intro i
  by_cases h : i=n
  · simpa only [toggle,if_pos h,Function.comp_def] using
      (continuous_of_discreteTopology (f:=Bool.not)).comp (continuous_apply i)
  · simpa only [toggle,if_neg h] using continuous_apply i

def toggleHomeo (n : ℕ) : Bits ≃ₜ Bits where
  toFun := toggle n
  invFun := toggle n
  left_inv x := by funext i; by_cases h : i=n <;> simp [toggle,h]
  right_inv x := by funext i; by_cases h : i=n <;> simp [toggle,h]
  continuous_toFun := toggle_cont n
  continuous_invFun := toggle_cont n

theorem toggle_tendsto (x : Bits) : Tendsto (fun n => toggle n x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  simp [toggle,hn.ne]

theorem nonmeagre_level (s : ℕ → Set Bits) (cover : ∀ x, ∃ n, x ∈ s n) :
    ∃ n, ¬IsMeagre (s n) := by
  by_contra! h
  have H : IsMeagre (⋃ n, s n) := isMeagre_iUnion h
  have eq : (⋃ n, s n) = univ := eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr (cover x)
  rw [eq] at H
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty H

theorem crosses (s : Set Bits) (regular : BaireMeasurableSet s) (large : ¬IsMeagre s) :
    ∀ᶠ n in atTop, ∃ x ∈ s, toggle n x ∈ s := by
  obtain ⟨u,hu,heq⟩ := regular.residualEq_isOpen
  have agree : ∀ᵇ x : Bits, x ∈ s ↔ x ∈ u := Filter.eventuallyEq_set.mp heq
  have hne : u.Nonempty := by
    by_contra! h
    apply large
    change ∀ᵇ x : Bits, x ∉ s
    filter_upwards [agree] with x hx
    intro hs; simpa [h] using hx.mp hs
  obtain ⟨a,ha⟩ := hne
  filter_upwards [(toggle_tendsto a).eventually (hu.mem_nhds ha)] with n hn
  let d := toggleHomeo n
  have hd : ∀ᵇ x : Bits, d x ∈ s ↔ d x ∈ u :=
    (tendsto_residual_of_isOpenMap d.continuous d.isOpenMap).eventually agree
  have both := agree.and hd
  have dense := dense_of_mem_residual both
  have hopen := hu.inter (hu.preimage d.continuous)
  obtain ⟨x,hx,hgood⟩ := dense.inter_open_nonempty _ hopen ⟨a,ha,hn⟩
  exact ⟨x,hgood.1.mpr hx.1,hgood.2.mpr hx.2⟩
end

section
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem large_slope (T : E →ₗ[𝕜] F) (hT : ¬Continuous T) (c : ℝ) :
    ∃ x, c*‖x‖ < ‖T x‖ := by
  by_contra! h
  exact hT (T.mkContinuous c h).continuous

theorem witnesses (T : E →ₗ[𝕜] F) (hT : ¬Continuous T) :
    ∃ v : ℕ → E, (∀ n, ‖v n‖ ≤ (1/2:ℝ)^n) ∧ ∀ n : ℕ, (n:ℝ) < ‖T (v n)‖ := by
  have one (n : ℕ) : ∃ x, ‖x‖ ≤ (1/2:ℝ)^n ∧ (n:ℝ) < ‖T x‖ := by
    let δ := (1/2:ℝ)^n
    have hd : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨y,hy⟩ := large_slope T hT (n/δ)
    have hy0 : y ≠ 0 := by rintro rfl; simpa using hy
    have hn := norm_pos_iff.mpr hy0
    let r : ℝ := δ/‖y‖
    have hr : 0 < r := div_pos hd hn
    refine ⟨(r:𝕜) • y,?_,?_⟩
    · rw [norm_smul,RCLike.norm_ofReal,abs_of_pos hr]
      change δ / ‖y‖ * ‖y‖ ≤ δ
      rw [div_mul_cancel₀ _ hn.ne']
    · rw [map_smul,norm_smul,RCLike.norm_ofReal,abs_of_pos hr]
      have h := mul_lt_mul_of_pos_left hy hr
      calc
        (n : ℝ) = r * ((n:ℝ)/δ * ‖y‖) := by dsimp [r]; field_simp
        _ < r * ‖T y‖ := h
  choose v hv1 hv2 using one
  exact ⟨v,hv1,hv2⟩
end

section
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

theorem summand_bound (v : ℕ → E) (n : ℕ) (x : Bits) : ‖summand v n x‖ ≤ ‖v n‖ := by
  unfold summand; split <;> simp

theorem sumBits_hasSum (v : ℕ → E) (hs : Summable fun n => ‖v n‖) (x : Bits) :
    HasSum (fun n => summand v n x) (sumBits v x) :=
  (Summable.of_norm_bounded hs (fun n => summand_bound v n x)).hasSum

theorem sumBits_continuous (v : ℕ → E) (hs : Summable fun n => ‖v n‖) :
    Continuous (sumBits v) := by
  apply continuous_tsum (u := fun n => ‖v n‖) _ hs (summand_bound v)
  intro n
  exact (continuous_of_discreteTopology (f := fun b : Bool => if b then v n else 0)).comp
    (continuous_apply n)

theorem sumBits_toggle (v : ℕ → E) (hs : Summable fun n => ‖v n‖) (x : Bits) (n : ℕ) :
    sumBits v (toggle n x) - sumBits v x = (if x n then -v n else v n) := by
  have diff := (sumBits_hasSum v hs (toggle n x)).sub (sumBits_hasSum v hs x)
  have h := hasSum_ite_eq n (if x n then -v n else v n)
  apply diff.unique
  apply h.congr_fun
  intro j
  by_cases hj : j=n
  · subst j; cases hx : x n <;> simp [summand,toggle,hx]
  · simp [summand,toggle,hj,Ne.symm hj]
end

section
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem obstruction (T : E →ₗ[𝕜] F) (hT : ¬Continuous T) :
    ∃ (v : ℕ → E) (m : ℕ), (∀ n, ‖v n‖ ≤ (1/2:ℝ)^n) ∧
      Continuous (sumBits v) ∧ ¬BaireMeasurableSet (level T (sumBits v) m) := by
  obtain ⟨v,small,large⟩ := witnesses T hT
  have summable : Summable fun n => ‖v n‖ := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) small (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  let s := level T (sumBits v)
  obtain ⟨m,nonmeagre⟩ := nonmeagre_level s (fun x => exists_nat_ge ‖T (sumBits v x)‖)
  refine ⟨v,m,small,sumBits_continuous v summable,?_⟩
  intro regular
  have pass := crosses (s m) regular nonmeagre
  obtain ⟨n,⟨x,hx,hy⟩,hn⟩ := (pass.and (eventually_gt_atTop (2*m))).exists
  change ‖T (sumBits v x)‖ ≤ (m:ℝ) at hx
  change ‖T (sumBits v (toggle n x))‖ ≤ (m:ℝ) at hy
  have diff : ‖T (sumBits v (toggle n x)) - T (sumBits v x)‖ = ‖T (v n)‖ := by
    rw [←map_sub,sumBits_toggle v summable]; cases h : x n <;> simp
  have bound := norm_sub_le (T (sumBits v (toggle n x))) (T (sumBits v x))
  rw [diff] at bound
  have more : (2:ℝ)*m < n := by exact_mod_cast hn
  linarith [large n]

theorem detection (T : E →ₗ[𝕜] F) : Continuous T ↔
    ∀ (g : Bits → E), Continuous g → ∀ m, BaireMeasurableSet (level T g m) := by
  constructor
  · intro h g hg m
    have hc : IsClosed (level T g m) := isClosed_le (h.comp hg).norm continuous_const
    borelize Bits
    exact hc.measurableSet.baireMeasurableSet
  · intro test
    by_contra h
    obtain ⟨v,m,_,hg,fail⟩ := obstruction T h
    exact fail (test _ hg m)
end

section
theorem unbounded_functional : ∃ T : ℓ²(ℕ, ℝ) →ₗ[ℝ] ℝ, (∀ n : ℕ, T (unitVectors n) = n) ∧ ¬Continuous T := by
  let V := Submodule.span ℝ (Set.range (unitVectors : ℕ → ℓ²(ℕ,ℝ)))
  let b : Module.Basis ℕ ℝ V := Module.Basis.span unitVectors.orthonormal.linearIndependent
  let L : V →ₗ[ℝ] ℝ := b.constr ℝ (fun n : ℕ => (n:ℝ))
  obtain ⟨T,hT⟩ := L.exists_extend
  have hv (n : ℕ) : T (unitVectors n) = n := by
    have e := LinearMap.congr_fun hT (b n)
    change T ((b n).val) = L (b n) at e
    have hb : (b n).val = unitVectors n := Module.Basis.coe_span_apply _ n
    rwa [hb,show L (b n) = (n:ℝ) by simp [L]] at e
  refine ⟨T,hv,?_⟩
  intro cont
  let A : ℓ²(ℕ,ℝ) →L[ℝ] ℝ := ⟨T,cont⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ‖A‖
  have ub := A.le_opNorm (unitVectors n)
  change ‖T (unitVectors n)‖ ≤ ‖A‖ * ‖unitVectors n‖ at ub
  rw [hv,unitVectors.orthonormal.norm_eq_one,mul_one,Real.norm_of_nonneg (Nat.cast_nonneg n)] at ub
  exact hn.not_ge ub
end

section
theorem full :
    (∀ (𝕜 E F : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →ₗ[𝕜] F),
      (Continuous T ↔ ∀ (g : Bits → E), Continuous g → ∀ m, BaireMeasurableSet (level T g m)) ∧
      (¬Continuous T → ∃ (v : ℕ → E) (m : ℕ), (∀ n, ‖v n‖ ≤ (1/2:ℝ)^n) ∧
        Continuous (sumBits v) ∧ ¬BaireMeasurableSet (level T (sumBits v) m)) ∧
      ((∀ s : Set Bits, BaireMeasurableSet s) → Continuous T)) ∧
    (∃ T : ℓ²(ℕ, ℝ) →ₗ[ℝ] ℝ, (∀ n : ℕ, T (unitVectors n) = n) ∧ ¬Continuous T) := by
  refine ⟨?_,unbounded_functional⟩
  intro 𝕜 E F _ _ _ _ _ _ T
  exact ⟨detection T,obstruction T,fun all => (detection T).mpr fun g _ m => all (level T g m)⟩
end

end OMA.S_mo_473306

theorem OMA.solution : type_of% @OMA.S_mo_473306.main := by
  exact OMA.S_mo_473306.full
