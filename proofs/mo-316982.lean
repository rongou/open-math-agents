import OMAStatements.S_mo_316982
import Mathlib

-- Credit: @pankajarm

open Polynomial Module

namespace X180w8

abbrev K3 := ℚ_[3]

noncomputable abbrev P0 : K3[X] := X ^ 4 + C 9

lemma P0_monic : P0.Monic := by
  unfold P0; monicity!

lemma P0_natDegree : P0.natDegree = 4 := by
  unfold P0; compute_degree!

lemma v_neg (x : K3) : Padic.valuation (-x) = Padic.valuation x := by
  by_cases hx : x = 0
  · simp [hx]
  have h1 : (-1 : K3) ≠ 0 := by norm_num
  have h2 : Padic.valuation ((-1 : K3) ^ 2) = 0 := by norm_num [Padic.valuation_one]
  rw [Padic.valuation_pow] at h2
  have h3 : Padic.valuation (-1 : K3) = 0 := by omega
  rw [show -x = (-1) * x by ring, Padic.valuation_mul h1 hx, h3, zero_add]

lemma v3 : Padic.valuation (3 : K3) = 1 := by
  have := Padic.valuation_p (p := 3)
  exact_mod_cast this

lemma v2 : Padic.valuation (2 : K3) = 0 := by
  rw [Padic.valuation_ofNat]
  simp [padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by norm_num)]

lemma v9 : Padic.valuation (9 : K3) = 2 := by
  rw [show (9 : K3) = 3 * 3 by norm_num, Padic.valuation_mul (by norm_num) (by norm_num), v3]
  norm_num

lemma v6 : Padic.valuation (6 : K3) = 1 := by
  rw [show (6 : K3) = 2 * 3 by norm_num, Padic.valuation_mul (by norm_num) (by norm_num), v3, v2]
  norm_num

lemma no_sq_6 (a : K3) : a ^ 2 ≠ 6 := by
  intro h
  have ha : a ≠ 0 := by rintro rfl; norm_num at h
  have := congrArg Padic.valuation h
  rw [Padic.valuation_pow, v6] at this
  omega

lemma no_sq_neg6 (a : K3) : a ^ 2 ≠ -6 := by
  intro h
  have ha : a ≠ 0 := by rintro rfl; norm_num at h
  have := congrArg Padic.valuation h
  rw [Padic.valuation_pow, v_neg, v6] at this
  omega

lemma no_fourth_neg9 (r : K3) : r ^ 4 ≠ -9 := by
  intro h
  have ha : r ≠ 0 := by rintro rfl; norm_num at h
  have := congrArg Padic.valuation h
  rw [Padic.valuation_pow, v_neg, v9] at this
  omega

lemma zmod3_no_sq : ∀ x : ZMod 3, x ^ 2 ≠ -1 := by decide

lemma no_sq_neg1 (u : K3) : u ^ 2 ≠ -1 := by
  intro h
  have hn : ‖u‖ ^ 2 = 1 := by
    rw [← norm_pow, h]; simp
  have hle : ‖u‖ ≤ 1 := by
    nlinarith [norm_nonneg u]
  let w : ℤ_[3] := ⟨u, hle⟩
  have hw : w ^ 2 = -1 := by
    apply Subtype.ext
    simp only [w, PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_one]
    exact h
  have := congrArg (PadicInt.toZMod (p := 3)) hw
  rw [map_pow, map_neg, map_one] at this
  exact zmod3_no_sq _ this

lemma no_sq_neg9 (b : K3) : b ^ 2 ≠ -9 := by
  intro h
  apply no_sq_neg1 (b / 3)
  rw [div_pow, h]; norm_num

lemma quad_eq (q : K3[X]) (hq : q.Monic) (hd : q.natDegree = 2) :
    q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  have h2 : q.coeff 2 = 1 := by
    have := hq.leadingCoeff; rwa [leadingCoeff, hd] at this
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp [h2]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [coeff_X, coeff_X_pow]

lemma alg_contra (a b c d : K3) (h3 : a + c = 0) (h2 : b + c * a + d = 0)
    (h1 : c * b + d * a = 0) (h0 : d * b = 9) : False := by
  have hc : c = -a := by linear_combination h3
  subst hc
  have hab : a * (d - b) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 hab with ha | hdb
  · subst ha
    apply no_sq_neg9 b
    have : d = -b := by linear_combination h2
    subst this
    linear_combination -h0
  · have hd : b = d := by linear_combination -hdb
    subst hd
    have hb : (b - 3) * (b + 3) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 hb with h | h
    · apply no_sq_6 a
      have : b = 3 := by linear_combination h
      subst this
      linear_combination -h2
    · apply no_sq_neg6 a
      have : b = -3 := by linear_combination h
      subst this
      linear_combination -h2

lemma P0_irred : Irreducible P0 := by
  rw [P0_monic.irreducible_iff_natDegree', P0_natDegree]
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg natDegree h
    rw [P0_natDegree] at this; simp at this
  intro f g hf hg hfg hdeg
  have hdeg' : g.natDegree = 1 ∨ g.natDegree = 2 := by
    simp only [Finset.mem_Ioc] at hdeg; omega
  have hfd : f.natDegree + g.natDegree = 4 := by
    rw [← hf.natDegree_mul hg, hfg, P0_natDegree]
  rcases hdeg' with h1 | h2
  · have hgx := hg.eq_X_add_C h1
    apply no_fourth_neg9 (-(g.coeff 0))
    have hr : g.IsRoot (-(g.coeff 0)) := by
      rw [hgx]; simp
    have : P0.IsRoot (-(g.coeff 0)) := by
      rw [← hfg]; simp [hr.eq_zero]
    simp [P0] at this
    linear_combination this
  · have hf2 : f.natDegree = 2 := by omega
    have ef := quad_eq f hf hf2
    have eg := quad_eq g hg h2
    set a := g.coeff 1
    set b := g.coeff 0
    set c := f.coeff 1
    set d := f.coeff 0
    have hprod : f * g = X ^ 4 + C (a + c) * X ^ 3 + C (b + c * a + d) * X ^ 2
        + C (c * b + d * a) * X + C (d * b) := by
      rw [ef, eg]; simp only [C_add, C_mul]; ring
    rw [hfg] at hprod
    have k3 := congrArg (coeff · 3) hprod
    have k2 := congrArg (coeff · 2) hprod
    have k1 := congrArg (coeff · 1) hprod
    have k0 := congrArg (coeff · 0) hprod
    simp only [P0, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
      at k3 k2 k1 k0
    norm_num at k3 k2 k1 k0
    exact alg_contra a b c d k3.symm k2.symm k1.symm k0.symm

noncomputable instance P0_fact : Fact (Irreducible P0) := ⟨P0_irred⟩

abbrev L3 := AdjoinRoot P0

noncomputable abbrev rt : L3 := AdjoinRoot.root P0

noncomputable abbrev pb : PowerBasis K3 L3 := AdjoinRoot.powerBasis P0_monic.ne_zero

lemma pb_dim : pb.dim = 4 := by simp [P0_natDegree]

instance L3_fin : Module.Finite K3 L3 := pb.finite

noncomputable def bL : Basis (Fin 4) K3 L3 := pb.basis.reindex (finCongr pb_dim)

lemma bL_apply (i : Fin 4) : bL i = rt ^ (i : ℕ) := by
  simp [bL]

noncomputable def eW : L3 ≃ₗ[K3] (Fin 4 → K3) := bL.equivFun

noncomputable def fW : Module.End K3 (Fin 4 → K3) := eW.conj (Algebra.lmul K3 L3 rt)

lemma fW_apply (x : Fin 4 → K3) : fW x = eW (rt * eW.symm x) := by
  simp [fW, LinearEquiv.conj_apply]

lemma rt4 : rt ^ 4 + 9 = 0 := by
  have := AdjoinRoot.eval₂_root P0
  simpa [P0, map_ofNat] using this

lemma rt_ne : rt ≠ 0 := by
  intro h
  have := rt4
  rw [h] at this
  have h9 : (9 : L3) = algebraMap K3 L3 9 := (map_ofNat _ 9).symm
  rw [zero_pow (by norm_num), zero_add, h9,
    map_eq_zero_iff _ (algebraMap K3 L3).injective] at this
  norm_num at this

lemma fW_bij : Function.Bijective fW := by
  have hm : Function.Bijective (fun y : L3 => rt * y) := by
    refine ⟨fun a b hab => mul_left_cancel₀ rt_ne hab, fun y => ⟨rt⁻¹ * y, ?_⟩⟩
    simp [rt_ne]
  have : (fW : (Fin 4 → K3) → (Fin 4 → K3)) = eW ∘ (fun y : L3 => rt * y) ∘ eW.symm := by
    funext x; simp [fW_apply]
  rw [this]
  exact eW.bijective.comp (hm.comp eW.symm.bijective)

lemma lmul_charpoly : (Algebra.lmul K3 L3 rt).charpoly = P0 := by
  rw [← LinearMap.charpoly_toMatrix _ pb.basis, ← Algebra.leftMulMatrix_apply]
  have := charpoly_leftMulMatrix pb
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic P0_monic] at this
  simpa using this

lemma fW_charpoly : fW.charpoly = P0 := by
  rw [fW, LinearEquiv.charpoly_conj, lmul_charpoly]

lemma fW_det : LinearMap.det fW = 9 := by
  rw [fW, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, ← Algebra.norm_apply]
  have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic P0_monic] at this
  simp only [AdjoinRoot.powerBasis_gen] at this
  rw [this, pb_dim]
  simp [P0]
  norm_num

lemma eW_bL (i : Fin 4) : eW (bL i) = Pi.single i 1 := by
  ext j
  simp [eW, Basis.equivFun_self, Pi.single_apply, eq_comm]

lemma eW_symm_single (i : Fin 4) : eW.symm (Pi.single i 1) = bL i := by
  rw [LinearEquiv.symm_apply_eq, eW_bL]

lemma fW_single0 : fW (Pi.single 0 1) = Pi.single 1 1 := by
  rw [fW_apply, eW_symm_single, bL_apply, ← eW_bL, bL_apply]
  simp

lemma fW_single2 : fW (Pi.single 2 1) = Pi.single 3 1 := by
  rw [fW_apply, eW_symm_single, bL_apply, ← eW_bL, bL_apply]
  simp [pow_succ, mul_comm]

lemma inv_sub (S : Submodule K3 (Fin 4 → K3)) (hS : ∀ x ∈ S, fW x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  let T := S.comap eW.toLinearMap
  have hT : ∀ y ∈ T, rt * y ∈ T := by
    intro y hy
    show eW (rt * y) ∈ S
    have := hS (eW y) hy
    rwa [fW_apply, LinearEquiv.symm_apply_apply] at this
  have hpoly : ∀ q : K3[X], ∀ y ∈ T, Polynomial.aeval rt q * y ∈ T := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      intro y hy
      rw [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact T.smul_mem a hy
    | add p q hp hq =>
      intro y hy
      rw [map_add, add_mul]
      exact T.add_mem (hp y hy) (hq y hy)
    | monomial n a ih =>
      intro y hy
      have := hT _ (ih y hy)
      convert this using 1
      simp [pow_succ]
      ring
  have hall : ∀ z : L3, ∀ y ∈ T, z * y ∈ T := by
    intro z
    induction z using AdjoinRoot.induction_on with
    | ih q =>
      rw [← AdjoinRoot.aeval_eq]
      exact hpoly q
  by_cases h : ∃ y ∈ T, y ≠ 0
  · right
    obtain ⟨y, hy, hy0⟩ := h
    rw [eq_top_iff]
    intro x _
    have : (eW.symm x * y⁻¹) * y ∈ T := hall _ y hy
    rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one] at this
    have h2 : eW (eW.symm x) ∈ S := this
    simpa using h2
  · left
    push Not at h
    rw [eq_bot_iff]
    intro x hx
    have : eW.symm x ∈ T := by
      show eW (eW.symm x) ∈ S
      simpa using hx
    have h0 := h _ this
    rw [Submodule.mem_bot]
    simpa using congrArg eW h0

noncomputable def VW : Submodule K3 (Fin 4 → K3) :=
  Submodule.span K3 (Set.range ![(Pi.single 0 1 : Fin 4 → K3), Pi.single 1 1])

noncomputable def UW : Submodule K3 (Fin 4 → K3) :=
  Submodule.span K3 (Set.range ![(Pi.single 0 1 : Fin 4 → K3), Pi.single 2 1])

lemma finrank_two (i j : Fin 4) (hij : i ≠ j) :
    finrank K3 (Submodule.span K3 (Set.range ![(Pi.single i 1 : Fin 4 → K3), Pi.single j 1]))
      = 2 := by
  have hli : LinearIndependent K3 ![(Pi.single i 1 : Fin 4 → K3), Pi.single j 1] := by
    have := (Pi.basisFun K3 (Fin 4)).linearIndependent.comp ![i, j] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [eq_comm])
    convert this using 1
    funext a
    fin_cases a <;> simp
  rw [finrank_span_eq_card hli]
  simp

lemma VW_rank : finrank K3 VW = 2 := finrank_two 0 1 (by decide)

lemma UW_rank : finrank K3 UW = 2 := finrank_two 0 2 (by decide)

lemma UW_coords (x : Fin 4 → K3) (hx : x ∈ UW) : x 1 = 0 ∧ x 3 = 0 := by
  let Z : Submodule K3 (Fin 4 → K3) :=
    LinearMap.ker (LinearMap.proj (R := K3) (φ := fun _ : Fin 4 => K3) 1) ⊓
      LinearMap.ker (LinearMap.proj (R := K3) (φ := fun _ : Fin 4 => K3) 3)
  have hle : UW ≤ Z := by
    rw [UW, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    fin_cases a <;> simp [Z, Pi.single_apply]
  have := hle hx
  simpa [Z] using this

lemma UW_fcoords (x : Fin 4 → K3) (hx : x ∈ UW) : fW x 0 = 0 ∧ fW x 2 = 0 := by
  let Z : Submodule K3 (Fin 4 → K3) :=
    LinearMap.ker (LinearMap.proj (R := K3) (φ := fun _ : Fin 4 => K3) 0) ⊓
      LinearMap.ker (LinearMap.proj (R := K3) (φ := fun _ : Fin 4 => K3) 2)
  have hle : UW ≤ Z.comap fW := by
    rw [UW, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    fin_cases a
    · simp [Z, fW_single0, Pi.single_apply]
    · simp [Z, fW_single2, Pi.single_apply]
  have := hle hx
  simpa [Z] using this

lemma not_iso : ¬ ∃ e : (Fin 4 → K3) ≃ₗ[K3] (Fin 4 → K3), (∀ x, e (fW x) = fW (e x)) ∧
    (∀ x, x ∈ VW ↔ e x ∈ UW) := by
  rintro ⟨e, he, hVU⟩
  have h0 : e (Pi.single 0 1) ∈ UW :=
    (hVU _).1 (Submodule.subset_span ⟨0, rfl⟩)
  have h1 : e (Pi.single 1 1) ∈ UW :=
    (hVU _).1 (Submodule.subset_span ⟨1, rfl⟩)
  have hf : e (Pi.single 1 1) = fW (e (Pi.single 0 1)) := by
    rw [← fW_single0, he]
  have c1 := UW_coords _ h1
  have c2 := UW_fcoords _ h0
  rw [← hf] at c2
  have hz : e (Pi.single 1 1) = 0 := by
    funext k
    fin_cases k
    · exact c2.1
    · exact c1.1
    · exact c2.2
    · exact c1.2
  have : (Pi.single 1 1 : Fin 4 → K3) = 0 := by
    have := congrArg e.symm hz
    simpa using this
  have := congrFun this 1
  simp at this

lemma weak_of (V : Submodule K3 (Fin 4 → K3)) (hV : finrank K3 V = 2) :
    OMA.S_mo_316982.Weak fW V := by
  refine ⟨?_, ?_⟩
  · rw [fW_det, hV, v9]; rfl
  intro S h
  rcases inv_sub S h with rfl | rfl
  · rw [LinearMap.det_eq_one_of_subsingleton]
    simp
  · have hdet : LinearMap.det (fW.restrict h) = LinearMap.det fW := by
      have : fW.restrict h = ((Submodule.topEquiv (R := K3) (M := Fin 4 → K3)).symm :
          (Fin 4 → K3) →ₗ[K3] (⊤ : Submodule K3 (Fin 4 → K3))) ∘ₗ fW ∘ₗ
          (Submodule.topEquiv (R := K3) (M := Fin 4 → K3) :
            (⊤ : Submodule K3 (Fin 4 → K3)) →ₗ[K3] (Fin 4 → K3)) := by
        ext x; rfl
      rw [this]
      have := LinearMap.det_conj fW (Submodule.topEquiv (R := K3) (M := Fin 4 → K3)).symm
      rw [LinearEquiv.symm_symm] at this
      exact this
    rw [hdet, fW_det, v9, top_inf_eq, hV]
    rfl

lemma charpoly_eq : fW.charpoly = (X ^ 4 + C 9 : ℤ[X]).map (Int.castRingHom K3) := by
  rw [fW_charpoly]
  simp [P0, map_ofNat]

lemma roots_norm (z : ℂ) (hz : ((X ^ 4 + C 9 : ℤ[X]).map (Int.castRingHom ℂ)).IsRoot z) :
    ‖z‖ ^ 2 = (3 : ℝ) := by
  simp [map_ofNat] at hz
  have h4 : z ^ 4 = -9 := by linear_combination hz
  have hn : ‖z‖ ^ 4 = 9 := by
    rw [← norm_pow, h4]; simp
  have h0 : 0 ≤ ‖z‖ ^ 2 := by positivity
  nlinarith [sq_nonneg (‖z‖ ^ 2 - 3), sq_nonneg (‖z‖ ^ 2 + 3)]

theorem sol316982 : type_of% @OMA.S_mo_316982.main :=
  ⟨fW, VW, UW, X ^ 4 + C 9, fW_bij, charpoly_eq, roots_norm, VW_rank, UW_rank,
    weak_of VW VW_rank, weak_of UW UW_rank, inv_sub, not_iso⟩

end X180w8

theorem OMA.solution : type_of% @OMA.S_mo_316982.main := X180w8.sol316982
