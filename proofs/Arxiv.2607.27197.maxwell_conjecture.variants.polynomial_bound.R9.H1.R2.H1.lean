import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R2
import Mathlib

-- Credit: @longvvy

/-!
A stack of widely separated copies preserves each sampled zero in each layer.
For the global Morse condition we use rational derivations of the real field.
The field extension lemma is adapted from @steves83's Erdos104.R3.H2.
The force and implicit-function lemmas are adapted from the merged Maxwell
polynomial_bound.R7.H1.R1.H1 and polynomial_bound.R9.H1.R1.H1 proofs.
-/

noncomputable section
namespace LayerTransfer
namespace H2Field
open Set KaehlerDifferential

/-- Prescribe the derivative of each element in a transcendence basis. -/
theorem prescribeBasis {ι K : Type} [Field K] [CharZero K] [Algebra ℚ K] {v : ι → K}
    (hv : IsTranscendenceBasis ℚ v) (w : ι → K) :
    ∃ δ : Derivation ℚ K K, ∀ i, δ (v i) = w i := by
  let P := MvPolynomial ι ℚ
  let F := IntermediateField.adjoin ℚ (range v)
  let : Algebra ℚ (FractionRing P) := OreLocalization.instAlgebra
  let : Algebra ℚ F := F.algebra'
  let : SMul ℚ F := (inferInstance : Algebra ℚ F).toSMul
  let e : FractionRing P ≃+* F := hv.1.aevalEquivField.toRingEquiv
  let : Algebra P F := (e.toRingHom.comp (algebraMap P (FractionRing P))).toAlgebra
  let : IsScalarTower ℚ P F := IsScalarTower.of_algebraMap_eq (R := ℚ) (S := P) (A := F)
    (fun r => (RingHom.map_rat_algebraMap (algebraMap P F) r).symm)
  let eP : FractionRing P ≃ₐ[P] F :=
    { e with commutes' := fun _ => rfl }
  let : IsFractionRing P F := IsLocalization.isLocalization_of_algEquiv _ eP
  let : Algebra.FormallyEtale P F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  let : Algebra.IsAlgebraic F K := hv.isAlgebraic_field
  let : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  let bF := (isBaseChange_of_formallyEtale ℚ P F).basis (mvPolynomialBasis ℚ ι)
  let bK := (isBaseChange_of_formallyEtale ℚ F K).basis bF
  have hb (i : ι) : bK i = D ℚ K (v i) := by
    change ((isBaseChange_of_formallyEtale ℚ F K).basis _) i = _
    rw [IsBaseChange.basis_apply]
    change map ℚ ℚ F K (((isBaseChange_of_formallyEtale ℚ P F).basis _) i) = _
    rw [IsBaseChange.basis_apply, mvPolynomialBasis_apply, map_D, map_D]
    congr 1
    change (e (algebraMap P (FractionRing P) (.X i)) : K) = v i
    exact hv.1.aevalEquivField_algebraMap_apply_coe (.X i) |>.trans (MvPolynomial.aeval_X _ _)
  refine ⟨linearMapEquivDerivation ℚ K (bK.constr K w), fun i => ?_⟩
  change bK.constr K w (D ℚ K (v i)) = w i
  rw [← hb, Module.Basis.constr_basis]

/-- Any prescribed coordinate velocities on an algebraically independent family extend to a
rational derivation of the ambient field. -/
theorem prescribe {ι K : Type} [Field K] [CharZero K] [Algebra ℚ K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) (w : ι → K) :
    ∃ δ : Derivation ℚ K K, ∀ i, δ (x i) = w i := by
  classical
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset (R := ℚ) hx.coe_range
  let f : ι → s := fun i => ⟨x i, hs (mem_range_self _)⟩
  have hf : Function.Injective f := fun i j h => hx.injective (congrArg Subtype.val h)
  let g : s → K := Function.extend f w (fun _ => 0)
  obtain ⟨δ, hδ⟩ := prescribeBasis hb g
  exact ⟨δ, fun i => (hδ (f i)).trans (hf.extend_apply _ _ _)⟩

end H2Field
open Arxiv.«2607.27197» Filter InnerProductSpace MeasureTheory
open scoped Topology Gradient RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)

abbrev Dual := E →L[ℝ] ℝ

lemma grad_zero {V : E → ℝ} {x} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v,w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A,hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w

lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x-a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x := by
  exact (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v
lemma coulomb_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 coulomb v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id
noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :=
  ∑ j, q j • coulomb (x - a j)

lemma force_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (force q a) x := by
  unfold force
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hk := (coulomb_smooth (sub_ne_zero.mpr (hx j))).comp x hs
  exact (contDiffAt_const (c := q j)).smul hk

lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-force q a x) := by
  rw [potential_derivative _ _ _ hx, force, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

lemma hessian_iff_inj {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Injective (fderiv ℝ (force q a) x) := by
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-force q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))] with y hy
    exact deriv_force q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.neg
  rw [hessian_iff, hh.fderiv_eq]
  change (fderiv ℝ (innerSL ℝ (E := E) ∘ (-force q a)) x).IsInvertible ↔ _
  rw [hd.fderiv]
  let L := fderiv ℝ (force q a) x
  constructor
  · rintro ⟨A, hA⟩ v w h
    apply A.injective
    change (A : E →L[ℝ] (E →L[ℝ] ℝ)) v = (A : E →L[ℝ] (E →L[ℝ] ℝ)) w
    rw [hA]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, h]
  · intro h
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp h
    let B := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
      (LinearMap.range_eq_top.mpr hsur)
    refine ⟨(B.trans (ContinuousLinearEquiv.neg ℝ)).trans (toDual ℝ E).toContinuousLinearEquiv, ?_⟩
    rfl


open Cardinal Filter Topology

abbrev Der := Derivation ℚ ℝ ℝ

theorem flexible {I : Type} [Finite I] :
    ∃ z : I → ℝ, ∀ v : I → ℝ, ∃ D : Der, ∀ i, D (z i) = v i := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have h : ℵ₀ ≤ #s := by
    by_contra! hsmall
    let F := IntermediateField.adjoin ℚ s
    haveI : Algebra.IsAlgebraic F ℝ := by
      have ht := hs.isAlgebraic_field
      rw [Subtype.range_coe] at ht
      exact ht
    have hF : #F ≤ ℵ₀ := (IntermediateField.cardinalMk_adjoin_le ℚ s).trans
      (sup_le (sup_le (by simp) hsmall.le) le_rfl)
    have hr : #ℝ ≤ ℵ₀ := (Algebra.IsAlgebraic.cardinalMk_le_max F ℝ).trans
      (max_le hF le_rfl)
    exact not_le_of_gt (by simpa using aleph0_lt_continuum : ℵ₀ < #ℝ) hr
  obtain ⟨e⟩ : Nonempty (I ↪ s) := (lt_aleph0_of_finite I).le.trans h
  exact ⟨_, H2Field.prescribe (hs.1.comp e e.injective)⟩

-- Coordinate velocities can be prescribed arbitrarily in each block.
def Free {s : ℕ} (q : Fin s → ℝ) (b : Fin s → E) : Prop :=
  ∀ (u : Fin s → ℝ) (v : Fin s → Fin 3 → ℝ),
    ∃ D : Der, (∀ i, D (q i) = u i) ∧ ∀ i k, D (b i k) = v i k

theorem ratFixed (D : Der) (q : ℚ) : D (q : ℝ) = 0 :=
  D.map_algebraMap q

theorem denseFree {s : ℕ} (q : Fin s → ℝ) (b : Fin s → E) :
    ∃ᶠ p : (Fin s → ℝ) × (Fin s → E) in 𝓝 (q,b), Free p.1 p.2 := by
  obtain ⟨z, hz⟩ := flexible (I := Fin s ⊕ (Fin s × Fin 3))
  have ratseq (x : ℝ) : ∃ r : ℕ → ℚ, Tendsto (fun n => (r n : ℝ)) atTop (𝓝 x) :=
    by
      obtain ⟨r,_,_,hr⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto Rat.cast_mono x
      exact ⟨r,hr⟩
  choose r hr using ratseq
  let Q (n : ℕ) (i : Fin s) := z (.inl i) + r (q i - z (.inl i)) n
  let B (n : ℕ) (i : Fin s) : E := WithLp.toLp 2
    (fun k => z (.inr (i,k)) + r (b i k - z (.inr (i,k))) n)
  have hQ : Tendsto Q atTop (𝓝 q) := tendsto_pi_nhds.mpr fun i => by
    simpa [Q] using (hr (q i - z (.inl i))).const_add (z (.inl i))
  have hB : Tendsto B atTop (𝓝 b) := tendsto_pi_nhds.mpr fun i => by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr ?_)
    intro k
    simpa [B] using (hr (b i k - z (.inr (i,k)))).const_add (z (.inr (i,k)))
  intro h
  obtain ⟨n,hn⟩ := ((hQ.prodMk_nhds hB).eventually h).exists
  apply hn
  intro u v
  obtain ⟨D,hD⟩ := hz (Sum.elim u (Function.uncurry v))
  refine ⟨D,fun i => ?_,fun i k => ?_⟩
  · simp [Q,map_add,hD,ratFixed]
  · simp [B,map_add,hD,ratFixed]

def ev (x : ℝ) : Der →ₗ[ℝ] ℝ where
  toFun D := D x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- The point and a normalized covector impose only five constraints on velocities.
-- A missing velocity in each column would give six independent constraints.
theorem freeBlock {s : ℕ} (hs : 6 ≤ s) {q : Fin s → ℝ} {b : Fin s → E}
    (h : Free q b) (x : E) (u : Fin 3 → ℝ) (k : Fin 3) (hk : u k = 1) :
    ∃ i, ∀ v : Fin 3 → ℝ, ∃ D : Der, (∀ j, D (x j) = 0) ∧
      (∀ j, D (u j) = 0) ∧ ∀ j, D (b i j) = v j := by
  classical
  let L : Der →ₗ[ℝ] ((Fin 3 → ℝ) × (Fin 2 → ℝ)) :=
    (LinearMap.pi fun j => ev (x j)).prod (LinearMap.pi fun j => ev (u (k.succAbove j)))
  by_contra! bad
  choose v hv using bad
  choose D hD using fun i => h 0 (fun t => if t = i then v i else 0)
  have li : LinearIndependent ℝ (fun i => L (D i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hi
    let Z : Der := (g i)⁻¹ • ∑ j, g j • D j
    have hZ : L Z = 0 := by simp only [Z, map_smul, map_sum, hg, smul_zero]
    have hx (j : Fin 3) : Z (x j) = 0 := congrFun (congrArg Prod.fst hZ) j
    have hu (j : Fin 3) : Z (u j) = 0 := by
      cases j using Fin.succAboveCases k with
      | p j => exact congrFun (congrArg Prod.snd hZ) j
      | x => rw [hk, Derivation.map_one_eq_zero]
    obtain ⟨j,hj⟩ := hv i Z hx hu
    apply hj
    change ev (b i j) Z = _
    simp only [Z,map_smul,map_sum]
    change (g i)⁻¹ • ∑ t, g t • (D t) (b i j) = _
    rw [Finset.sum_eq_single i]
    · simp [fun t => (hD t).2,hi]
    · intro t _ ht
      simp [(hD t).2,Ne.symm ht]
    · simp
  have hc := li.fintype_card_le_finrank
  simp [Module.finrank_prod] at hc
  omega

lemma di (D : Der) {r : ℝ} (hr : r ≠ 0) :
    D r⁻¹ = -(D r) / r ^ 2 := by
  have h := D.leibniz r r⁻¹
  rw [mul_inv_cancel₀ hr,Derivation.map_one_eq_zero,smul_eq_mul,smul_eq_mul] at h
  field_simp at h ⊢
  nlinarith

lemma ladder (D : Der) {r c : ℝ} (hr : r ≠ 0) (hc : D (r^2) = 2*c) (m : ℕ) :
    D ((r^(m+1))⁻¹) = -((m:ℝ)+1)*c*(r^(m+1+2))⁻¹ := by
  rw [di D (pow_ne_zero _ hr), D.leibniz_pow]
  rw [D.leibniz_pow] at hc
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat, pow_one, Nat.reduceSub] at hc ⊢
  have he : c = r * D r := by linarith
  rw [he,pow_add,pow_succ]
  field_simp
  ring

-- Repeated differentiation produces all moments of the inverse squared radii.
-- A Vandermonde matrix then recovers the individual numerators.
lemma isolate {m : ℕ} {r a : Fin m → ℝ} {D : Der} {c : ℝ}
    (hc : c ≠ 0) (hr : ∀ j, r j ≠ 0) (hd : ∀ j, D (r j ^ 2) = 2*c)
    (ha : ∀ j, D (a j) = 0) (hinj : Function.Injective (fun j => r j ^ 2))
    (hz : ∑ j, a j * (r j ^ 3)⁻¹ = 0) : ∀ j, a j = 0 := by
  have hall (k : ℕ) : ∑ j, a j * (r j ^ (2*k+3))⁻¹ = 0 := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      have h := congrArg D ih
      rw [map_sum,map_zero] at h
      refine (mul_eq_zero.mp (show (-(((2*k+2:ℕ):ℝ)+1)*c) *
          (∑ j, a j * (r j ^ (2*k.succ+3))⁻¹) = 0 from ?_)).resolve_left
          (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hc)
      rw [Finset.mul_sum, ← h]
      apply Finset.sum_congr rfl
      intro j _
      rw [D.leibniz, ha,smul_zero,add_zero,smul_eq_mul,
        show 2*k+3 = 2*k+2+1 by omega,ladder D (hr j) (hd j),
        show 2*k.succ+3 = 2*k+2+1+2 by omega]
      ring
  have hh : (fun j => a j * (r j ^ 3)⁻¹) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun j => (r j ^ 2)⁻¹) (fun i j h => hinj (inv_injective h))
    intro i
    rw [← hall i.val]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add,pow_mul,inv_pow,mul_inv]
    ring
  exact fun j => (mul_eq_zero.mp (congrFun hh j)).resolve_right (inv_ne_zero (pow_ne_zero 3 (hr j)))

def dot (u : Fin 3 → ℝ) (w : E) : ℝ := u 0*w 0 + u 1*w 1 + u 2*w 2

lemma sq3 (w : E) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,add_assoc]

def axis (t : ℝ) : E := EuclideanSpace.single 0 t

@[simp] lemma ax0 (t : ℝ) : axis t 0 = t := by simp [axis]
@[simp] lemma ax1 (t : ℝ) : axis t 1 = 0 := by simp [axis]
@[simp] lemma ax2 (t : ℝ) : axis t 2 = 0 := by simp [axis]

def coeff (n : ℕ) (j : Fin (n+1)) : ℝ := (-1 : ℝ)^j.val * (n.choose j.val : ℝ)

lemma coeff_ne (n : ℕ) (j : Fin (n+1)) : coeff n j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne')

lemma fixedCoeff (D : Der) (n : ℕ) (j : Fin (n+1)) : D (coeff n j) = 0 := by
  simp [coeff,D.leibniz,D.leibniz_pow,Derivation.map_natCast]

-- At a free column one can shift every squared radius by the same
-- infinitesimal while keeping the numerators of the projected field fixed.
theorem transverse {n : ℕ} {d : ℝ} (hd : 0 < d) (hdf : ∀ D : Der, D d = 0)
    (y : E) (u : Fin 3 → ℝ) (k : Fin 3) (hk : u k = 1)
    (hmove : ∀ v : Fin 3 → ℝ, ∃ D : Der, (∀ j, D (u j) = 0) ∧ ∀ j, D (y j) = v j)
    (hw : ∀ j : Fin (n+1), y - axis (j.val*d) ≠ 0)
    (hz : ∑ j : Fin (n+1), coeff n j * dot u (y - axis (j.val*d)) *
      (‖y - axis (j.val*d)‖^3)⁻¹ = 0) : False := by
  let w (j : Fin (n+1)) := y - axis (j.val*d)
  have r2 (j : Fin (n+1)) : ‖w j‖^2 = (y 0 - j.val*d)^2 + y 1^2 + y 2^2 := by
    simp [w,sq3]
  have dd (D : Der) (j : Fin (n+1)) : D (j.val*d) = 0 := by
    simp [D.leibniz,hdf,Derivation.map_natCast]
  obtain ⟨D₀,hu₀,h₀⟩ := hmove ![1,0,0]
  obtain ⟨D₁,hu₁,h₁⟩ := hmove ![0,1,0]
  obtain ⟨D₂,hu₂,h₂⟩ := hmove ![0,0,1]
  have hinj : Function.Injective (fun j => ‖w j‖^2) := by
    intro i j he
    simp only [r2,add_left_inj] at he
    have h := congrArg D₀ he
    norm_num [D₀.leibniz_pow,dd,h₀,smul_eq_mul] at h
    exact Fin.ext (h.resolve_right hd.ne')
  have z₀ : (![1,0,0] : Fin 3 → ℝ) 2 = 0 := rfl
  have z₁ : (![0,1,0] : Fin 3 → ℝ) 2 = 0 := rfl
  have z₂ : (![0,0,1] : Fin 3 → ℝ) 2 = 1 := rfl
  have hdir : ∃ a b : ℝ, u 1*a + u 2*b = 0 ∧ y 1*a + y 2*b ≠ 0 := by
    by_cases h : y 1*u 2 + y 2*(-u 1) = 0
    · have e₁ := congrArg D₁ h
      have e₂ := congrArg D₂ h
      norm_num [D₁.leibniz, D₂.leibniz, hu₁,hu₂,h₁,h₂,z₁,z₂,smul_eq_mul] at e₁ e₂
      refine ⟨1,0,by simp [e₂],?_⟩
      simp only [mul_one,mul_zero,add_zero]
      intro hh
      have hh' := congrArg D₁ hh
      norm_num [h₁] at hh'
    · exact ⟨u 2,-u 1,by ring,h⟩
  obtain ⟨a,b,hab,hc⟩ := hdir
  obtain ⟨D,hu,hy⟩ := hmove ![0,a,b]
  have hd2 (j : Fin (n+1)) : D (‖w j‖ ^ 2) = 2*(y 1*a+y 2*b) := by
    rw [r2]
    norm_num [D.leibniz_pow,hy,dd,smul_eq_mul,show (![0,a,b] : Fin 3 → ℝ) 2 = b from rfl]
    ring
  have ha (j : Fin (n+1)) : D (coeff n j * dot u (w j)) = 0 := by
    rw [D.leibniz, fixedCoeff,smul_zero,add_zero]
    suffices D (dot u (w j)) = 0 by rw [this,smul_zero]
    simp [dot,w,D.leibniz,hdf,hu,hy,smul_eq_mul,hab,show (![0,a,b] : Fin 3 → ℝ) 2 = b from rfl]
  have he := isolate (r := fun j => ‖w j‖) hc
    (fun j => norm_ne_zero_iff.mpr (hw j)) hd2 ha hinj hz 0
  have e := (mul_eq_zero.mp he).resolve_left (coeff_ne _ _)
  simp [w,dot] at e
  have f (D : Der) (hu : ∀ j, D (u j) = 0) : u 0*D (y 0) + u 1*D (y 1) + u 2*D (y 2) = 0 := by
    simpa [D.leibniz,smul_eq_mul,hu] using congrArg D e
  have f₀ := f D₀ hu₀
  have f₁ := f D₁ hu₁
  have f₂ := f D₂ hu₂
  norm_num [h₀,h₁,h₂,z₀,z₁,z₂] at f₀ f₁ f₂
  fin_cases k <;> simp [f₀,f₁,f₂] at hk

def vel (D : Der) (x : E) : E := WithLp.toLp 2 (fun k => D (x k))

lemma inner3 (x y : E) : ⟪x,y⟫_ℝ = dot x.ofLp y := by
  simp [dot,PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]

lemma normVel (D : Der) (x : E) (hx : x ≠ 0) :
    D ‖x‖ = ‖x‖⁻¹ * ⟪x, vel D x⟫_ℝ := by
  have he := congrArg D (sq3 x)
  norm_num [D.leibniz_pow,smul_eq_mul] at he
  rw [inner3]
  field_simp [norm_ne_zero_iff.mpr hx]
  simp [dot,vel]
  linarith

lemma kernelVel (D : Der) {x : E} (h : x ≠ 0) :
    vel D (coulomb x) = fderiv ℝ coulomb x (vel D x) := by
  have hn := norm_ne_zero_iff.mpr h
  have hnorm : HasFDerivAt (fun z : E => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    simpa using dist_derivative 0 x h
  have hder := ((hasDerivAt_inv (pow_ne_zero 3 hn)).comp_hasFDerivAt x
      (hnorm.pow 3)).smul (hasFDerivAt_id x)
  change HasFDerivAt coulomb _ x at hder
  rw [hder.fderiv]
  ext k
  simp [vel,coulomb,D.leibniz,di D (pow_ne_zero 3 hn),D.leibniz_pow,normVel D x h,
    smul_eq_mul,ContinuousLinearMap.smulRight_apply]
  ring

lemma forceVel {m : ℕ} (D : Der) (p : Fin m → ℝ) (a : Fin m → E) (x : E)
    (he : force p a x = 0) (ha : ∀ j k, D (a j k) = 0) (hx : ∀ j, x ≠ a j) :
    (∑ j, D (p j) • coulomb (x - a j)) + fderiv ℝ (force p a) x (vel D x) = 0 := by
  have hder (j : Fin m) := ((coulomb_smooth (sub_ne_zero.mpr (hx j))).differentiableAt
    one_ne_zero).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (a j))
  have hf := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hder j).const_smul (p j))
  change HasFDerivAt (force p a) _ x at hf
  rw [hf.fderiv,_root_.sum_apply,← Finset.sum_add_distrib]
  have hD : vel D (force p a x) = 0 := by rw [he]; ext; simp [vel]
  rw [← hD]
  have hv (j : Fin m) : vel D (x - a j) = vel D x := by ext k; simp [vel,ha]
  ext k
  let πk : E →L[ℝ] ℝ := EuclideanSpace.proj k
  change πk (∑ j, _) = D (πk (force p a x))
  rw [force,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hvel := kernelVel D (sub_ne_zero.mpr (hx j))
  rw [hv] at hvel
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,← hvel]
  simp [πk,vel,D.leibniz,smul_eq_mul,add_comm,mul_comm]

def weights (n : ℕ) {s : ℕ} (q : Fin s → ℝ) (l : Fin ((n+1)*s)) : ℝ :=
  coeff n (finProdFinEquiv.symm l).1 * q (finProdFinEquiv.symm l).2

def sites (n : ℕ) {s : ℕ} (b : Fin s → E) (d : ℝ) (l : Fin ((n+1)*s)) : E :=
  b (finProdFinEquiv.symm l).2 + axis ((finProdFinEquiv.symm l).1.val*d)

@[simp] lemma wt {n s : ℕ} (q : Fin s → ℝ) (j : Fin (n+1)) (i : Fin s) :
    weights n q (finProdFinEquiv (j,i)) = coeff n j * q i := by simp [weights]

@[simp] lemma site {n s : ℕ} (b : Fin s → E) (d : ℝ) (j : Fin (n+1)) (i : Fin s) :
    sites n b d (finProdFinEquiv (j,i)) = b i + axis (j.val*d) := by simp [sites]

lemma freeInjective {s : ℕ} {q : Fin s → ℝ} {b : Fin s → E}
    (hf : Free q b) (n : ℕ) {d : ℝ} (hd : 0 < d) :
    Function.Injective (sites n b d) := by
  intro a a'
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨j',i'⟩,rfl⟩ := finProdFinEquiv.surjective a'
  simp only [site]
  intro he
  have hi : i = i' := by
    by_contra hn
    obtain ⟨D,_,hD⟩ := hf 0 (fun l _ => if l = i then 1 else 0)
    have h := congrArg (fun x : E => D (x 1)) he
    simp [hD,Ne.symm hn] at h
  subst i'
  have h := congrArg (fun x : E => x 0) he
  simp [hd.ne'] at h
  have hj : j = j' := Fin.ext h
  rw [hj]

lemma freeWeights {s : ℕ} (hs : 6 ≤ s) {q : Fin s → ℝ} {b : Fin s → E}
    (hf : Free q b) (n : ℕ) :
    (∀ i, weights n q i ≠ 0) ∧ (∑ i, q i) ≠ 0 := by
  obtain ⟨D,hD,_⟩ := hf (fun _ => 1) 0
  constructor
  · intro l
    obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective l
    rw [wt]
    refine mul_ne_zero (coeff_ne _ _) (fun he => ?_)
    simpa [he] using hD i
  · intro h
    have he := congrArg D h
    have hs' : s ≠ 0 := by omega
    simp [map_sum,hD,hs'] at he

-- Differentiating the equilibrium with respect to one charge at a time places
-- each column field in the range of the spatial derivative. The transverse
-- calculation rules out a nonzero vector orthogonal to that range.
theorem regular {s : ℕ} (hs : 6 ≤ s) {q : Fin s → ℝ} {b : Fin s → E}
    (hf : Free q b) (n : ℕ) {d : ℝ} (hd : 0 < d) (hdf : ∀ D : Der, D d = 0)
    (x : E) (he : x ∈ equilibria (weights n q) (sites n b d)) :
    HasNondegenerateHessianAt (potential (weights n q) (sites n b d)) x := by
  obtain ⟨hx,hzero⟩ := (mem_eq _ _ _).mp he
  let L := (fderiv ℝ (force (weights n q) (sites n b d)) x).toLinearMap
  rw [hessian_iff_inj _ _ hx]
  suffices LinearMap.range L = ⊤ from
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) rfl).mpr
      (LinearMap.range_eq_top.mp this)
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro z hz
  change z = 0
  by_contra hne
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! h
    exact hne (by ext j; exact h j)
  let u : Fin 3 → ℝ := fun l => z l / z k
  have uk : u k = 1 := div_self hk
  obtain ⟨i,hi⟩ := freeBlock hs hf x u k uk
  apply transverse (n := n) hd hdf (x - b i) u k uk
  · intro v
    obtain ⟨D,h₁,h₂,h₃⟩ := hi (-v)
    exact ⟨D,h₂,fun j => by simp [h₁,h₃]⟩
  · intro j
    rw [sub_sub,← site]
    exact sub_ne_zero.mpr (hx _)
  obtain ⟨D,hD,hB⟩ := hf (fun l => if l = i then 1 else 0) 0
  have hA (l : Fin ((n+1)*s)) (t : Fin 3) : D (sites n b d l t) = 0 := by
    obtain ⟨⟨j,r⟩,rfl⟩ := finProdFinEquiv.surjective l
    fin_cases t <;> simp [hB,D.leibniz,hdf]
  have hL := forceVel D (weights n q) (sites n b d) x hzero hA hx
  have hmem : (∑ l, D (weights n q l) • coulomb (x - sites n b d l)) ∈ LinearMap.range L := by
    refine ⟨-vel D x, ?_⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left hL).symm
  have hor := (Submodule.mem_orthogonal _ _).mp hz _ hmem
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at hor
  have hsimp (j : Fin (n+1)) (l : Fin s) :
      D (weights n q (finProdFinEquiv (j,l))) = if l = i then coeff n j else 0 := by
    rw [wt,D.leibniz,fixedCoeff,hD]
    simp
  simp only [hsimp,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,site,← sub_sub, sum_inner, real_inner_smul_left, coulomb] at hor
  rw [← zero_div (z k),← hor,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner3]
  simp only [dot,u]
  ring

section
variable {U V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace U] [CompleteSpace V] in
private theorem spatial_derivative {G : U × V → V} {p : U × V}
    (h : DifferentiableAt ℝ G p) :
    fderiv ℝ (fun u => G (p.1, u)) p.2 =
      (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ U V) := by
  rcases p with ⟨t, u⟩
  exact (h.hasFDerivAt.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) t u)).fderiv

/-- An implicit branch keeps the field zero and the spatial derivative invertible. -/
theorem implicit_branch (G : U × V → V) (t₀ : U) (u₀ : V)
    (hs : ContDiffAt ℝ 1 G (t₀, u₀)) (hz : G (t₀, u₀) = 0)
    (hinv : (fderiv ℝ (fun u => G (t₀, u)) u₀).IsInvertible) :
    ∃ u : U → V, u t₀ = u₀ ∧ ContDiffAt ℝ 1 u t₀ ∧
      ∀ᶠ t in 𝓝 t₀, G (t, u t) = 0 ∧
        (fderiv ℝ (fun v => G (t, v)) (u t)).IsInvertible := by
  let p : U × V := (t₀, u₀)
  change ContDiffAt ℝ 1 G p at hs
  change (fderiv ℝ (fun u => G (p.1, u)) p.2).IsInvertible at hinv
  rw [spatial_derivative (hs.differentiableAt one_ne_zero)] at hinv
  let u := hs.implicitFunction one_ne_zero hinv
  have hu : ContDiffAt ℝ 1 u t₀ := hs.contDiffAt_implicitFunction one_ne_zero hinv
  have hu₀ : u t₀ = u₀ := hs.implicitFunction_apply_self one_ne_zero hinv
  refine ⟨u, hu₀, hu, ?_⟩
  have hcont : ContinuousAt (fun z : U × V =>
      (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ U V)) p := by
    have hdf := (hs.fderiv_right (m := 0) (by simp)).continuousAt
    fun_prop
  have hopen : IsOpen {L : V →L[ℝ] V | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hinvNear := hcont.tendsto (hopen.mem_nhds hinv)
  have hdiff : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ G z :=
    (hs.eventually (by norm_num)).mono fun z h => h.differentiableAt one_ne_zero
  have ht : Tendsto (fun t => (t, u t)) (𝓝 t₀) (𝓝 p) :=
    tendsto_id.prodMk_nhds (hu.continuousAt.tendsto.trans (by rw [hu₀]))
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, ht hinvNear, ht hdiff]
    with t hEq hInv hDiff
  exact ⟨hEq.trans hz, spatial_derivative hDiff ▸ hInv⟩

end

abbrev Data (s : ℕ) := (Fin s → ℝ) × (Fin s → E)
abbrev Param (s : ℕ) := ℝ × Data s

def disp (j l : ℕ) (t : ℝ) (y : E) : E :=
  t • y + axis ((j:ℝ) - (l:ℝ))

def shift (j : ℕ) (t : ℝ) (y : E) : E :=
  y + axis ((j:ℝ)*t⁻¹)

-- Here t is the reciprocal spacing. In layer j's translated coordinates,
-- the other layers contribute a smooth term with a factor of t squared.
def localField {n s : ℕ} (j : Fin (n+1)) (z : Param s × E) : E :=
  ∑ l : Fin (n+1), if l = j then force z.1.2.1 z.1.2.2 z.2 else
    (coeff n l / coeff n j * z.1.1 ^ 2) •
      ∑ i : Fin s, z.1.2.1 i • coulomb (disp j.val l.val z.1.1 (z.2 - z.1.2.2 i))

lemma localAtZero {n s : ℕ} (j : Fin (n+1)) (p : Data s) (y : E) :
    localField j ((0,p),y) = force p.1 p.2 y := by
  simp [localField]

lemma axis_inj : Function.Injective axis := by
  intro t u h
  simpa using congrArg (fun x : E => x 0) h

lemma disp_zero {i j : ℕ} (h : i ≠ j) (x : E) : disp i j 0 x ≠ 0 := by
  intro he
  have e := congrArg (fun v : E => v 0) he
  simp [disp,sub_eq_zero,h] at e

lemma localSmooth {n s : ℕ} (j : Fin (n+1)) (p : Data s) (x : E)
    (ha : ∀ i, x ≠ p.2 i) : ContDiffAt ℝ 1 (@localField n s j) ((0,p),x) := by
  let z : Param s × E := ((0,p),x)
  unfold localField
  apply ContDiffAt.sum
  intro l _
  by_cases hl : l = j
  · simp only [if_pos hl,force]
    apply ContDiffAt.sum
    intro i _
    refine ContDiffAt.smul (f := fun w : Param s × E => w.1.2.1 i) (g := fun w => coulomb (w.2 - w.1.2.2 i)) (by fun_prop) ?_
    exact (coulomb_smooth (sub_ne_zero.mpr (ha i))).comp (f := fun w : Param s × E =>
      w.2 - w.1.2.2 i) z (by fun_prop)
  · simp only [if_neg hl]
    refine ContDiffAt.smul (f := fun w : Param s × E => coeff n l / coeff n j * w.1.1 ^ 2)
      (g := fun w => ∑ i : Fin s, w.1.2.1 i • coulomb (disp j.val l.val w.1.1 (w.2 - w.1.2.2 i))) (by fun_prop) ?_
    apply ContDiffAt.sum
    intro i _
    refine ContDiffAt.smul (f := fun w : Param s × E => w.1.2.1 i)
      (g := fun w => coulomb (disp j.val l.val w.1.1 (w.2 - w.1.2.2 i))) (by fun_prop) ?_
    have h : j.val ≠ l.val := fun e => hl (Fin.ext e.symm)
    exact (coulomb_smooth (disp_zero h (x - p.2 i))).comp (f := fun w : Param s × E =>
      disp j.val l.val w.1.1 (w.2 - w.1.2.2 i)) z (by unfold disp; fun_prop)

lemma shift_sub (i j : ℕ) (t : ℝ) (ht : t ≠ 0) (x b : E) :
    t • (shift i t x - shift j t b) = disp i j t (x - b) := by
  ext k
  fin_cases k <;> simp [shift,disp,axis,smul_eq_mul]
  field_simp
  ring

lemma rescale {t : ℝ} (ht : 0 < t) (x : E) :
    t ^ 2 • coulomb (t • x) = coulomb x := by
  rw [coulomb,norm_smul,Real.norm_of_nonneg ht.le,smul_smul,smul_smul,coulomb]
  congr 1
  rw [mul_pow,mul_inv]
  field_simp

lemma localForce {n s : ℕ} (j : Fin (n+1)) (t : ℝ) (ht : 0 < t) (p : Data s) (x : E) :
    force (weights n p.1) (sites n p.2 t⁻¹) (shift j.val t x) =
      coeff n j • localField j ((t,p),x) := by
  unfold force localField
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l = j
  · subst l
    simp [force,shift,Finset.smul_sum,mul_smul]
  · simp only [if_neg hl,wt,site,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← shift_sub _ _ _ ht.ne']
    change (coeff n l * p.1 i) • coulomb (shift j.val t x - shift l.val t (p.2 i)) = _
    rw [mul_smul,← rescale ht (shift j.val t x - shift l.val t (p.2 i))]
    simp only [smul_smul]
    congr 1
    field_simp [coeff_ne n j]

theorem pad {n s : ℕ} (hn : 0 < n) (hs : n ≤ s) (q : Fin n → ℝ) (b : Fin n → E) :
    ∃ p : Data s, force p.1 p.2 = force q b ∧ ∀ i, ∃ j, p.2 i = b j := by
  let e (i : Fin n) : Fin s := i.castLE hs
  let r (i : Fin s) : Fin n := if h : i.val < n then ⟨i.val,h⟩ else ⟨0,hn⟩
  let q' (i : Fin s) := if i.val < n then q (r i) else 0
  refine ⟨(q',b ∘ r),?_,fun i => ⟨r i,rfl⟩⟩
  funext y
  symm
  apply Finset.sum_of_injOn e
  · exact (show Function.Injective e from fun i j he => Fin.ext (congrArg (fun t : Fin s => t.val) he)).injOn
  · intro i _
    exact Finset.mem_univ _
  · intro i _ hi
    have h : ¬ i.val < n := fun h => hi ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩
    simp [q',h]
  · intro i _
    simp [q',r,e,i.isLt]

theorem branches {n s : ℕ} (p : Data s) (T : Finset E)
    (hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria p.1 p.2) :
    ∃ y : (Fin (n+1) × T) → Param s → E,
      (∀ r, y r (0,p) = r.2.val ∧ ContinuousAt (y r) (0,p)) ∧
      ∀ᶠ z in 𝓝 ((0,p) : Param s), ∀ r, localField r.1 (z,y r z) = 0 := by
  have h (r : Fin (n+1) × T) :
      ∃ y : Param s → E, (y (0,p) = r.2.val ∧ ContinuousAt y (0,p)) ∧
        ∀ᶠ z in 𝓝 ((0,p) : Param s), localField r.1 (z,y z) = 0 := by
    obtain ⟨he,hm⟩ := hT _ r.2.property
    obtain ⟨ha,hz⟩ := (mem_eq _ _ _).mp he
    have hj := (hessian_iff_inj _ _ ha).mp hm
    have hv : (fderiv ℝ (fun x => localField r.1 ((0,p),x)) r.2.val).IsInvertible := by
      simp only [localAtZero]
      let L := fderiv ℝ (force p.1 p.2) r.2.val
      have hsurj := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hj
      exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hj)
        (LinearMap.range_eq_top.mpr hsurj),rfl⟩
    obtain ⟨y,hy,hc,hz'⟩ := implicit_branch (@localField n s r.1) (0,p) r.2.val
      (localSmooth _ _ _ ha) ((localAtZero _ _ _).trans hz) hv
    exact ⟨y,⟨hy,hc.continuousAt⟩,hz'.mono fun _ h => h.1⟩
  choose y hy hz using h
  exact ⟨y,hy,eventually_all.mpr hz⟩

theorem apart {s : ℕ} {p : Data s} {f g : Param s → E}
    (hf : ContinuousAt f (0,p)) (hg : ContinuousAt g (0,p))
    {i j : ℕ} (h : i = j → f (0,p) ≠ g (0,p)) :
    ∀ᶠ z in 𝓝 ((0,p) : Param s), 0 < z.1 → shift i z.1 (f z) ≠ shift j z.1 (g z) := by
  by_cases he : i = j
  · subst j
    have hn : (f (0,p),g (0,p)) ∈ (Set.diagonal E)ᶜ := h rfl
    filter_upwards [(hf.tendsto.prodMk_nhds hg.tendsto)
      (isClosed_diagonal.isOpen_compl.mem_nhds hn)] with z hz _ eq
    exact hz (add_right_cancel eq)
  · have hc : ContinuousAt (fun z : Param s => disp i j z.1 (f z - g z)) (0,p) := by
      unfold disp
      exact (continuousAt_fst.smul (hf.sub hg)).add continuousAt_const
    filter_upwards [hc.eventually (isOpen_compl_singleton.mem_nhds
      (disp_zero he (f (0,p) - g (0,p))))] with z hz ht heq
    apply hz
    rw [← shift_sub _ _ _ ht.ne',heq,sub_self,smul_zero]
    exact Set.mem_singleton _

lemma realize {s : ℕ} (p : Data s) {P : Param s → Prop}
    (h : ∀ᶠ z in 𝓝 ((0,p) : Param s), P z) :
    ∃ (t : ℝ) (w : Data s), 0 < t ∧ (∀ D : Der, D t⁻¹ = 0) ∧ Free w.1 w.2 ∧ P (t,w) := by
  rw [Filter.Eventually,nhds_prod_eq] at h
  obtain ⟨U,hU,V,hV,hh⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨r,_,hr,hr'⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto Rat.cast_mono (0:ℝ)
  obtain ⟨l,hl⟩ := (hr'.eventually (show ∀ᶠ x in 𝓝 (0:ℝ), x ∈ U from hU)).exists
  obtain ⟨w,hw,hf⟩ := ((denseFree p.1 p.2).and_eventually
    (show ∀ᶠ w in 𝓝 p, w ∈ V from hV)).exists
  refine ⟨(r l : ℝ),w,hr l,fun D => ?_,hw,hh ⟨hl,hf⟩⟩
  rw [← Rat.cast_inv,ratFixed]

theorem many {n s : ℕ} (p : Data s) (T : Finset E)
    (hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria p.1 p.2) :
    ∃ (w : Data s) (d : ℝ) (S : Finset E), Free w.1 w.2 ∧ 0 < d ∧
      (∀ D : Der, D d = 0) ∧ (∀ x ∈ S, x ∈ equilibria (weights n w.1) (sites n w.2 d)) ∧
      (n+1)*T.card ≤ S.card := by
  classical
  obtain ⟨y,hy,hzero⟩ := branches (n := n) p T hT
  let z₀ : Param s := (0,p)
  let Y (z : Param s) (r : Fin (n+1) × T) := shift r.1.val z.1 (y r z)
  have hinj : ∀ᶠ z in 𝓝 z₀, 0 < z.1 → Function.Injective (Y z) := by
    suffices h : ∀ᶠ z in 𝓝 z₀, ∀ r r', 0 < z.1 → Y z r = Y z r' → r = r' from
      h.mono fun _ hz ht _ _ => hz _ _ ht
    apply eventually_all.mpr
    intro r
    apply eventually_all.mpr
    intro r'
    by_cases he : r = r'
    · exact Eventually.of_forall (fun _ _ _ => he)
    have hne : r.1.val = r'.1.val → y r z₀ ≠ y r' z₀ := by
      intro eq e
      dsimp only [z₀] at e
      rw [(hy r).1,(hy r').1] at e
      exact he (Prod.ext (Fin.ext eq) (Subtype.ext e))
    exact (apart (hy r).2 (hy r').2 hne).mono fun _ hz ht eq => (hz ht eq).elim
  have haway : ∀ᶠ z in 𝓝 z₀, ∀ r l, 0 < z.1 → Y z r ≠ sites n z.2.2 z.1⁻¹ l := by
    apply eventually_all.mpr
    intro r
    apply eventually_all.mpr
    intro l
    obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective l
    simp only [site]
    apply apart (i := r.1.val) (j := j.val) (g := fun z : Param s => z.2.2 i)
      (hy r).2 (by fun_prop)
    intro _
    rw [(hy r).1]
    exact ((mem_eq _ _ _).mp (hT _ r.2.property).1).1 i
  obtain ⟨t,w,ht,hd,hf,hz,hj,ha⟩ := realize p (hzero.and (hinj.and haway))
  refine ⟨w,t⁻¹,Finset.univ.image (Y (t,w)),hf,inv_pos.mpr ht,hd,?_,?_⟩
  · intro x hx
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
    refine (mem_eq _ _ _).mpr ⟨fun l => ha r l ht, ?_⟩
    exact (localForce r.1 t ht w (y r (t,w))).trans (by rw [hz r, smul_zero])
  · rw [Finset.card_image_of_injective _ (hj ht)]
    simp

end LayerTransfer
end

open LayerTransfer Arxiv.«2607.27197»

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R2.H1 := by
  intro n hn s _ _ v b _ _ T hT
  have hs : 6 ≤ s := le_max_right _ _
  obtain ⟨p, hp, ha⟩ := pad hn (show n ≤ s from le_max_left _ _) v b
  have ht : ∀ x ∈ T, x ∈ nondegenerateEquilibria p.1 p.2 := by
    intro x hx
    obtain ⟨he,hr⟩ := hT _ hx
    obtain ⟨h₁,h₂⟩ := (mem_eq _ _ _).mp he
    have h₃ (i : Fin s) : x ≠ p.2 i := by
      obtain ⟨j,hj⟩ := ha i
      rw [hj]
      exact h₁ j
    refine ⟨(mem_eq _ _ _).mpr ⟨h₃,by rw [hp,h₂]⟩, (hessian_iff_inj _ _ h₃).mpr ?_⟩
    rw [hp]
    exact (hessian_iff_inj _ _ h₁).mp hr
  obtain ⟨w,d,S,hf,hd,hdf,hS,hcard⟩ := many (n := n) p T ht
  obtain ⟨hw,hq⟩ := freeWeights hs hf n
  have hr := regular hs hf n hd hdf
  exact ⟨weights n w.1, sites n w.2 d, S, freeInjective hf n hd, hw,
    ⟨d,w.1,w.2,hd,hq,fun j i => ⟨wt _ j i, site _ _ j i⟩⟩,
    hr, fun x hx => ⟨hS x hx,hr x (hS x hx)⟩, hcard⟩
