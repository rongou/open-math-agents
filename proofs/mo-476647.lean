import OMAStatements.S_mo_476647
import Mathlib

-- Problem: mo-476647
-- Upstream: https://mathoverflow.net/questions/476647
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_476647

open OMA.S_mo_476647
open scoped Manifold ContDiff RealInnerProductSpace BigOperators
open Metric Module Function Set

universe u

abbrev E := EuclideanSpace ℝ (ULift.{u} (Fin 3))
abbrev S := sphere (0 : E.{u}) 1
abbrev V := Model 1

local instance : Fact (finrank ℝ E.{u} = 2 + 1) := ⟨by simp [E]⟩

noncomputable def cdet {k : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (B : Module.Basis (Fin k) ℝ U) : ContinuousAlternatingMap ℝ U ℝ (Fin k) := by
  let : FiniteDimensional ℝ U := B.finiteDimensional_of_finite
  refine { B.det with cont := ?_ }
  change Continuous (fun v => B.det v)
  simp only [Module.Basis.det_apply]
  apply Continuous.matrix_det
  apply continuous_matrix (f := fun v : Fin k → U => B.toMatrix v)
  intro i j
  change Continuous (fun v : Fin k → U => B.repr (v j) i)
  exact ((B.coord i).toContinuousLinearMap.continuous).comp (continuous_apply j)

lemma cdet_apply {k : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (B : Module.Basis (Fin k) ℝ U) (m : Fin k → U) :
    cdet B m = B.det m := rfl

lemma cdet_ne_zero_of_li {k : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (B : Module.Basis (Fin k) ℝ U) (m : Fin k → U) (hm : LinearIndependent ℝ m) : cdet B m ≠ 0 := by
  let : FiniteDimensional ℝ U := B.finiteDimensional_of_finite
  rw [cdet_apply]
  have hf : Fintype.card (Fin k) = finrank ℝ U := Module.finrank_eq_card_basis B |>.symm
  let C := basisOfLinearIndependentOfCardEqFinrank' m hm hf
  have hC : (⇑C : Fin k → U) = m := coe_basisOfLinearIndependentOfCardEqFinrank' m hm hf
  rw [← hC]
  exact (B.isUnit_det C).ne_zero

noncomputable def B3 : Module.Basis (Fin 3) ℝ E.{u} :=
  (EuclideanSpace.basisFun (ULift.{u} (Fin 3)) ℝ).toBasis.reindex Equiv.ulift

noncomputable def B2 : Module.Basis (Fin 2) ℝ V :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

noncomputable def incD (x : S.{u}) :
    TangentSpace 𝓘(ℝ, V) x →L[ℝ] E.{u} :=
  mvfderiv 𝓘(ℝ, V) (fun x : S.{u} => (x : E.{u})) x

lemma inc_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E.{u}) ∞ (fun x : S.{u} => (x : E.{u})) :=
  contMDiff_coe_sphere

lemma incD_range (x : S.{u}) : (incD x).range = (ℝ ∙ (x : E.{u}))ᗮ :=
  range_mvfderiv_subtypeVal x

lemma incD_inj (x : S.{u}) : Injective (incD x) :=
  injective_mvfderiv_subtypeVal_sphere x

noncomputable def omega : TwoForm 1 S.{u} :=
  fun x => ((cdet B3.{u}).curryLeft (x : E.{u})).compContinuousLinearMap (incD x)

lemma omega_ne (x : S.{u}) (v : TangentSpace 𝓘(ℝ, V) x)
    (hv : ∀ w : TangentSpace 𝓘(ℝ, V) x, omega x ![v,w] = 0) : v = 0 := by
  by_contra hn
  obtain ⟨w, hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ)
    (M := TangentSpace 𝓘(ℝ, V) x) (by change 1 < finrank ℝ V; simp [V, Model]) hn
  have hli : LinearIndependent ℝ ![incD x v, incD x w] := by
    have hh := hw.map' (incD x).toLinearMap (LinearMap.ker_eq_bot.mpr (incD_inj x))
    have heq : ((incD x).toLinearMap ∘ ![v,w]) = ![incD x v, incD x w] := by
      funext i
      fin_cases i <;> rfl
    rwa [heq] at hh
  have horth : ∀ u : TangentSpace 𝓘(ℝ, V) x, incD x u ∈ (ℝ ∙ (x : E.{u}))ᗮ := by
    intro u
    rw [← incD_range]
    exact ⟨u, rfl⟩
  have hspan : Submodule.span ℝ (range ![incD x v, incD x w]) ≤ (ℝ ∙ (x : E.{u}))ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> apply horth
  have hx : (x : E.{u}) ∉ (ℝ ∙ (x : E.{u}))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq]
    simp [norm_eq_of_mem_sphere x]
  have h3 : LinearIndependent ℝ (Fin.cons (x : E.{u}) ![incD x v, incD x w]) :=
    linearIndependent_finCons.mpr ⟨hli, fun hh => hx (hspan hh)⟩
  have hh := cdet_ne_zero_of_li B3.{u} _ h3
  apply hh
  convert hv w using 1
  change cdet B3.{u} _ = cdet B3.{u} _
  congr 1
  funext i
  fin_cases i <;> rfl

lemma chart_smooth (p : S.{u}) :
    ContDiff ℝ ∞ (fun y : V => ((chartAt V p).symm y : E.{u})) := by
  have h := (contMDiff_iff.mp inc_smooth).2 p (0 : E.{u})
  change ContDiffOn ℝ ∞ (fun y : V => ((chartAt V p).symm y : E.{u})) _ at h
  have ht : (chartAt V p).target = univ := by
    change (stereographic' 2 (-p)).target = univ
    simp
  have ht' : (chartAt E.{u} (0 : E.{u})).source = univ := rfl
  exact contDiffOn_univ.mp (by simpa [mfld_simps, ht, ht'] using h)

lemma chart_form_smooth (p : S.{u}) :
    ContDiffOn ℝ ∞ (formInChart omega p) (chartAt V p).target := by
  let g : V → S.{u} := (chartAt V p).symm
  let G : V → E.{u} := fun y => (g y : E.{u})
  have hG : ContDiff ℝ ∞ G := chart_smooth p
  have ht : (chartAt V p).target = univ := by
    change (stereographic' 2 (-p)).target = univ
    simp
  have he (y : V) : incD (g y) ∘L
      (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) g y) ∘L
      (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap = fderiv ℝ G y := by
    have hg : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) g y :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas V p) (by rw [ht]; trivial)
    have hinc := inc_smooth.mdifferentiableAt (x := g y) (by simp)
    unfold incD mvfderiv
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc
      (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E.{u}) (fun x : S.{u} => (x : E.{u})) (g y)),
      ← mfderiv_comp y hinc hg]
    rw [mfderiv_eq_fderiv]
    rfl
  let D := cdet B2
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hD : ∀ a : ContinuousAlternatingMap ℝ V ℝ (Fin 2), a = a B • D := by
    intro a
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    change a.toAlternatingMap = a.toAlternatingMap B • B.det
    exact a.toAlternatingMap.eq_smul_basis_det B
  have hscalar : ContDiff ℝ ∞
      (fun y : V => cdet B3.{u} ![G y, fderiv ℝ G y (B 0), fderiv ℝ G y (B 1)]) := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
    apply (cdet B3.{u}).toContinuousMultilinearMap.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact hG
    · exact hfd.clm_apply contDiff_const
    · exact hfd.clm_apply contDiff_const
  have hf : formInChart omega p =
      fun y : V => cdet B3.{u} ![G y, fderiv ℝ G y (B 0), fderiv ℝ G y (B 1)] • D := by
    funext y
    rw [hD (formInChart omega p y)]
    congr 1
    unfold formInChart omega
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply]
    change cdet B3.{u} _ = cdet B3.{u} _
    congr 1
    funext i
    fin_cases i
    · rfl
    · exact DFunLike.congr_fun (he y) (B 0)
    · exact DFunLike.congr_fun (he y) (B 1)
  rw [hf]
  exact (hscalar.smul contDiff_const).contDiffOn

lemma omega_symplectic : IsSymplectic omega.{u} := by
  refine ⟨fun p => ⟨chart_form_smooth p, ?_⟩, omega_ne⟩
  intro y hy
  ext m
  change (extDerivWithin (formInChart omega p) (chartAt V p).target y).toAlternatingMap m = 0
  apply AlternatingMap.map_linearDependent
  intro h
  have := h.fintype_card_le_finrank
  simp [Model] at this


noncomputable def pole : S.{u} :=
  ⟨(EuclideanSpace.basisFun (ULift.{u} (Fin 3)) ℝ) (ULift.up 0), by
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.basisFun (ULift.{u} (Fin 3)) ℝ).norm_eq_one _⟩

lemma pole_ne_neg (x : S.{u}) : x ≠ -x := ne_neg_of_mem_unit_sphere ℝ x

local instance : ConnectedSpace S.{u} :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere (by
    rw [← Module.finrank_eq_rank ℝ E.{u}]
    simp [E]) (0 : E.{u}) zero_le_one)

lemma dense_away_pole (x : S.{u}) : Dense ({x}ᶜ : Set S.{u}) := by
  apply dense_compl_singleton_iff_not_open.mpr
  intro h
  have he : ({x} : Set S.{u}) = univ :=
    IsClopen.eq_univ ⟨isClosed_singleton, h⟩ (singleton_nonempty x)
  have hneg : -x ∈ ({x} : Set S.{u}) := by rw [he]; trivial
  exact pole_ne_neg x (mem_singleton_iff.mp hneg).symm

noncomputable def height (x : S.{u}) : ℝ := innerSL ℝ (pole : E.{u}) (x : E.{u})

noncomputable def F (x : S.{u}) (_ : Fin 1) : ℝ := height x

lemma height_smooth : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ height.{u} :=
  (innerSL ℝ (pole : E.{u})).contMDiff.comp inc_smooth

lemma F_smooth : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ, Fin 1 → ℝ) ∞ F.{u} :=
  contMDiff_pi_space.mpr fun _ => height_smooth

lemma heightD (x : S.{u}) :
    mvfderiv 𝓘(ℝ,V) height x = (innerSL ℝ (pole : E.{u})).comp (incD x) := by
  unfold height incD mvfderiv
  rw [show (fun x : S.{u} => innerSL ℝ (pole : E.{u}) (x : E.{u})) =
    (innerSL ℝ (pole : E.{u})) ∘ (fun x : S.{u} => (x : E.{u})) from rfl]
  rw [mfderiv_comp x ((ContinuousLinearMap.contMDiff (n := ∞) (innerSL ℝ (pole : E.{u}))).mdifferentiableAt (by simp)) _]
  · rw [ContinuousLinearMap.mfderiv_eq]
    rfl
  · exact inc_smooth.mdifferentiableAt (by simp)

lemma heightD_ne (x : S.{u}) (h1 : x ≠ pole) (h2 : x ≠ -pole) :
    mvfderiv 𝓘(ℝ,V) height x ≠ 0 := by
  intro hz
  have ho : (pole : E.{u}) ∈ ((ℝ ∙ (x : E.{u}))ᗮ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [← incD_range x] at hy
    obtain ⟨v, rfl⟩ := hy
    have h := DFunLike.congr_fun hz v
    rw [heightD x] at h
    simpa [real_inner_comm] using h
  rw [Submodule.orthogonal_orthogonal] at ho
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ho
  have hnorm := congrArg norm hr
  rw [norm_smul, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere pole, mul_one, Real.norm_eq_abs] at hnorm
  have habs : |r| = |(1 : ℝ)| := by simpa using hnorm
  rcases abs_eq_abs.mp habs with h | h
  · apply h1
    apply Subtype.ext
    simpa [h] using hr
  · apply h2
    apply Subtype.ext
    have hh : -(x : E.{u}) = (pole : E.{u}) := by simpa [h] using hr
    simpa using congrArg Neg.neg hh

lemma F_dense : Dense {x : S.{u} | LinearIndependent ℝ
    (fun i : Fin 1 => mvfderiv 𝓘(ℝ,V) (fun y => F y i) x)} := by
  apply ((dense_away_pole pole).inter_of_isOpen_right
    (dense_away_pole (-pole)) isOpen_compl_singleton).mono
  intro x hx
  rw [Set.mem_ofPred_eq, linearIndependent_unique_iff]
  exact heightD_ne x (by simpa using hx.1) (by simpa using hx.2)

lemma omega_solve (x : S.{u}) (l : TangentSpace 𝓘(ℝ,V) x →L[ℝ] ℝ) :
    ∃ v : TangentSpace 𝓘(ℝ,V) x, ∀ w : TangentSpace 𝓘(ℝ,V) x, l w = omega x ![v,w] := by
  let T := TangentSpace 𝓘(ℝ,V) x
  let : FiniteDimensional ℝ T := by change FiniteDimensional ℝ V; infer_instance
  let L : T →ₗ[ℝ] Module.Dual ℝ T :=
    { toFun := fun v =>
        { toFun := fun w => omega x ![v,w]
          map_add' := by
            intro w z
            have h := (omega x).map_update_add ![v,w] 1 w z
            convert h using 2 <;> congr 1 <;> funext i <;> fin_cases i <;> simp
          map_smul' := by
            intro a w
            have h := (omega x).map_update_smul ![v,w] 1 a w
            convert h using 2 <;> congr 1 <;> funext i <;> fin_cases i <;> simp }
      map_add' := by
        intro v w
        ext z
        change omega x ![v+w,z] = omega x ![v,z] + omega x ![w,z]
        have h := (omega x).map_update_add ![v,z] 0 v w
        convert h using 2 <;> congr 1 <;> funext i <;> fin_cases i <;> simp
      map_smul' := by
        intro a v
        ext z
        change omega x ![a • v,z] = a • omega x ![v,z]
        have h := (omega x).map_update_smul ![v,z] 0 a v
        convert h using 2 <;> congr 1 <;> funext i <;> fin_cases i <;> simp }
  have hinj : Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply omega_ne x v
    intro w
    exact DFunLike.congr_fun hv w
  have hsur : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := ℝ) (V := T)).symm).mp hinj
  obtain ⟨v,hv⟩ := hsur l.toLinearMap
  refine ⟨v, fun w => ?_⟩
  exact (DFunLike.congr_fun hv w).symm

lemma F_integrable : IsIntegrable omega.{u} F := by
  refine ⟨F_smooth, F_dense, ?_⟩
  intro x
  obtain ⟨v,hv⟩ := omega_solve x (mvfderiv 𝓘(ℝ,V) height x)
  refine ⟨fun _ => v, fun _ => hv, fun _ _ => ?_⟩
  exact (omega x).map_eq_zero_of_eq (i := 0) (j := 1) _ rfl (by decide)

lemma height_pole : height.{u} pole = 1 := by
  simp [height, norm_eq_of_mem_sphere pole]

lemma height_neg_pole : height.{u} (-pole) = -1 := by
  simp [height, norm_eq_of_mem_sphere pole]

lemma height_range : range height.{u} = Icc (-1) 1 := by
  apply subset_antisymm
  · rintro _ ⟨x,rfl⟩
    have h := abs_real_inner_le_norm (pole : E.{u}) (x : E.{u})
    rw [norm_eq_of_mem_sphere pole, norm_eq_of_mem_sphere x, mul_one] at h
    exact abs_le.mp h
  · have h := isPreconnected_univ.intermediate_value
        (a := -pole) (b := pole) (mem_univ _) (mem_univ _) height_smooth.continuous.continuousOn
    simpa [height_pole, height_neg_pole] using h

lemma F_range : range F.{u} = univ.pi (fun _ : Fin 1 => Icc (-1 : ℝ) 1) := by
  ext y
  rw [mem_univ_pi]
  constructor
  · rintro ⟨x,rfl⟩ i
    have h : height x ∈ range height := ⟨x,rfl⟩
    rw [height_range] at h
    exact h
  · intro h
    have hh := h 0
    rw [← height_range] at hh
    obtain ⟨x,hx⟩ := hh
    exact ⟨x, funext fun i => (Subsingleton.elim (0 : Fin 1) i) ▸ hx⟩


def normal : Fin 2 → Fin 1 → ℤ := ![fun _ => -1, fun _ => 1]

def pairing (j : Fin 2) (y : Fin 1 → ℝ) : ℝ := ∑ i, (normal j i : ℝ) * y i

lemma pairing_zero (y : Fin 1 → ℝ) : pairing 0 y = -y 0 := by
  simp [pairing, normal]

lemma pairing_one (y : Fin 1 → ℝ) : pairing 1 y = y 0 := by
  simp [pairing, normal]

lemma active_basis (v : Fin 1 → ℝ) (hv : v 0 = -1 ∨ v 0 = 1) :
    ∃ b : Module.Basis {j : Fin 2 // pairing j v = 1} ℤ (Fin 1 → ℤ),
      ∀ j, b j = normal j.val := by
  rcases hv with hv | hv
  · let j0 : {j : Fin 2 // pairing j v = 1} := ⟨0, by rw [pairing_zero, hv]; norm_num⟩
    have hj : ∀ j : {j : Fin 2 // pairing j v = 1}, j.val = 0 := by
      rintro ⟨j,hj⟩
      fin_cases j
      · rfl
      · change pairing 1 v = 1 at hj
        rw [pairing_one, hv] at hj
        norm_num at hj
    let : Unique {j : Fin 2 // pairing j v = 1} :=
      ⟨⟨j0⟩, fun j => Subtype.ext (hj j)⟩
    let b := (Module.Basis.singleton {j : Fin 2 // pairing j v = 1} ℤ).map
      ((LinearEquiv.neg ℤ).trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm)
    refine ⟨b, fun j => ?_⟩
    rw [hj j]
    ext i
    simp [b, normal]
  · let j1 : {j : Fin 2 // pairing j v = 1} := ⟨1, by rw [pairing_one, hv]⟩
    have hj : ∀ j : {j : Fin 2 // pairing j v = 1}, j.val = 1 := by
      rintro ⟨j,hj⟩
      fin_cases j
      · change pairing 0 v = 1 at hj
        rw [pairing_zero, hv] at hj
        norm_num at hj
      · rfl
    let : Unique {j : Fin 2 // pairing j v = 1} :=
      ⟨⟨j1⟩, fun j => Subtype.ext (hj j)⟩
    let b := (Module.Basis.singleton {j : Fin 2 // pairing j v = 1} ℤ).map
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
    refine ⟨b, fun j => ?_⟩
    rw [hj j]
    ext i
    simp [b, normal]

lemma F_delzant : IsDelzant (range F.{u}) := by
  refine ⟨isCompact_range F_smooth.continuous, ?_, 2, normal, fun _ => 1, ?_, ?_, ?_⟩
  · rw [F_range]
    have ho : IsOpen (univ.pi (fun _ : Fin 1 => Ioo (-1 : ℝ) 1)) :=
      isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
    have hs : univ.pi (fun _ : Fin 1 => Ioo (-1 : ℝ) 1) ⊆
        univ.pi (fun _ : Fin 1 => Icc (-1 : ℝ) 1) := by
      exact fun y hy => mem_univ_pi.mpr (fun i => Ioo_subset_Icc_self (mem_univ_pi.mp hy i))
    exact ⟨0, (interior_maximal hs ho) (by simp)⟩
  · rw [F_range]
    ext y
    change y ∈ univ.pi (fun _ : Fin 1 => Icc (-1 : ℝ) 1) ↔ ∀ j, pairing j y ≤ 1
    rw [mem_univ_pi]
    constructor
    · intro h j
      have h0 := h 0
      fin_cases j
      · change pairing 0 y ≤ 1
        rw [pairing_zero]; linarith [h0.1]
      · change pairing 1 y ≤ 1
        rw [pairing_one]; exact h0.2
    · intro h i
      have h0 := h 0
      have h1 := h 1
      rw [pairing_zero] at h0
      rw [pairing_one] at h1
      rw [Subsingleton.elim i 0]
      exact ⟨by linarith, h1⟩
  · intro j
    change normal j ≠ 0 ∧ ∃ y, pairing j y = 1 ∧ ∀ k, k ≠ j → pairing k y < 1
    fin_cases j
    · refine ⟨?_, fun _ => -1, by change pairing 0 (fun _ => -1) = 1; rw [pairing_zero]; norm_num, ?_⟩
      · intro h
        have hh := congrFun h 0
        norm_num [normal] at hh
      · intro k hk
        fin_cases k
        · contradiction
        · change pairing 1 (fun _ => -1) < 1
          rw [pairing_one]; norm_num
    · refine ⟨?_, fun _ => 1, by change pairing 1 (fun _ => 1) = 1; rw [pairing_one], ?_⟩
      · intro h
        have hh := congrFun h 0
        norm_num [normal] at hh
      · intro k hk
        fin_cases k
        · change pairing 0 (fun _ => 1) < 1
          rw [pairing_zero]; norm_num
        · contradiction
  · intro v hv
    change ∃ b : Module.Basis {j : Fin 2 // pairing j v = 1} ℤ (Fin 1 → ℤ),
      ∀ j, b j = normal j.val
    rw [F_range, extremePoints_pi, mem_univ_pi] at hv
    have h := hv 0
    rw [extremePoints_Icc (by norm_num)] at h
    exact active_basis v (by simpa using h)

local instance : AddAction (Torus 1) S.{u} where
  vadd _ x := x
  zero_vadd _ := rfl
  add_vadd _ _ _ := rfl

lemma trivial_inf (ξ : Fin 1 → ℝ) (x : S.{u}) :
    infinitesimalAction ξ x = 0 := by
  unfold infinitesimalAction
  change mfderiv 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,V) (fun _ => x) 0 _ = 0
  rw [mfderiv_const]
  rfl

lemma trivial_hamiltonian : IsHamiltonianAction omega.{u} := by
  refine ⟨contMDiff_snd, fun _ => 0, contMDiff_const, ?_, ?_⟩
  · intros
    rfl
  · intro ξ x v
    rw [trivial_inf]
    simp [mvfderiv_const]
    exact ((omega x).map_coord_zero (m := ![0,v]) 0 rfl).symm

lemma F_not_moment : ¬ IsMomentMap omega.{u} F := by
  intro h
  obtain ⟨x,hx⟩ := F_dense.nonempty
  rw [Set.mem_ofPred_eq, linearIndependent_unique_iff] at hx
  apply hx
  ext v
  have hh := h.2.2 (fun _ => 1) x v
  rw [trivial_inf] at hh
  rw [(omega x).map_coord_zero (m := ![0,v]) 0 rfl] at hh
  simpa [F] using hh

lemma counter : ¬ (type_of% @OMA.S_mo_476647.main.{u}) := by
  intro h
  exact F_not_moment (h (n := 1) (M := S.{u}) omega F omega_symplectic
    trivial_hamiltonian F_integrable F_delzant)

end OMA.Aux_mo_476647

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476647.main) := by
  exact OMA.Aux_mo_476647.counter
