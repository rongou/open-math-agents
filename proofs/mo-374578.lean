import OMAStatements.S_mo_374578
import Mathlib
-- Credit: @pankajarm

namespace OMA.P_mo_374578

open OMA.S_mo_374578

theorem core {M A : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedRing A]
    [NormedAlgebra ℝ A] (Θ : M → A → M)
    (hΘ : ContDiff ℝ 2 (fun q : M × A => Θ q.1 q.2)) (h1 : ∀ p, Θ p 1 = p)
    (B : A →L[ℝ] A →L[ℝ] A) (hB1 : ∀ Y, B 1 Y = Y) (hB2 : ∀ g, B g 1 = g)
    (hact : ∀ p g h, Θ (Θ p g) h = Θ p (B g h)) (X Y : A) (p : M) :
    lieBracketVF (fun q => fderiv ℝ (Θ q) 1 X) (fun q => fderiv ℝ (Θ q) 1 Y) p =
      fderiv ℝ (Θ p) 1 (B X Y - B Y X) := by
  -- smoothness facts
  have hp : ∀ q, ContDiff ℝ 2 (Θ q) := fun q =>
    hΘ.comp (contDiff_const.prodMk contDiff_id)
  have hpd : ∀ q g, DifferentiableAt ℝ (Θ q) g := fun q g =>
    ((hp q).differentiable (by norm_num)) g
  have hD : ContDiff ℝ 1 (fun q => fderiv ℝ (Θ q) 1) :=
    ContDiff.fderiv (f := Θ) (g := fun _ => (1 : A)) hΘ contDiff_const (by norm_num)
  have hDY : ∀ Z : A, Differentiable ℝ (fun q => fderiv ℝ (Θ q) 1 Z) := fun Z =>
    (hD.clm_apply contDiff_const).differentiable (by norm_num)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (Θ p)) 1 :=
    ((hp p).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) 1
  -- step 1
  have E1 : ∀ g Z, fderiv ℝ (Θ (Θ p g)) 1 Z = fderiv ℝ (Θ p) g (B g Z) := by
    intro g Z
    have hf : Θ (Θ p g) = fun h => Θ p (B g h) := funext (hact p g)
    have : HasFDerivAt (fun h => Θ p (B g h)) ((fderiv ℝ (Θ p) g).comp (B g)) 1 := by
      have h0 := (hpd p g).hasFDerivAt
      rw [← hB2 g] at h0
      have := h0.comp (1 : A) (B g).hasFDerivAt
      rw [hB2 g] at this
      exact this
    rw [hf, this.fderiv]
    rfl
  -- step 2
  have E2 : ∀ Z W : A, fderiv ℝ (fun q => fderiv ℝ (Θ q) 1 W) p (fderiv ℝ (Θ p) 1 Z) =
      fderiv ℝ (Θ p) 1 (B Z W) + fderiv ℝ (fderiv ℝ (Θ p)) 1 Z W := by
    intro Z W
    have L : HasFDerivAt (fun g => fderiv ℝ (Θ (Θ p g)) 1 W)
        ((fderiv ℝ (fun q => fderiv ℝ (Θ q) 1 W) p).comp (fderiv ℝ (Θ p) 1)) 1 := by
      have a := (hDY W (Θ p 1)).hasFDerivAt
      rw [h1] at a
      have b := (hpd p 1).hasFDerivAt
      have := HasFDerivAt.comp (1 : A) (g := fun q => fderiv ℝ (Θ q) 1 W) (by rw [h1]; exact a) b
      exact this
    have R : HasFDerivAt (fun g => fderiv ℝ (Θ p) g (B g W))
        ((fderiv ℝ (Θ p) 1).comp (B.flip W) + (fderiv ℝ (fderiv ℝ (Θ p)) 1).flip (B 1 W)) 1 :=
      hD2.hasFDerivAt.clm_apply (B.flip W).hasFDerivAt
    have hfun : (fun g => fderiv ℝ (Θ (Θ p g)) 1 W) = fun g => fderiv ℝ (Θ p) g (B g W) :=
      funext fun g => E1 g W
    rw [hfun] at L
    have := congrArg (fun T => T Z) (L.unique R)
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.flip_apply, hB1] at this
    exact this
  have hsym : IsSymmSndFDerivAt ℝ (Θ p) 1 :=
    ((hp p).contDiffAt).isSymmSndFDerivAt (by simp)
  unfold lieBracketVF
  rw [E2, E2, hsym X Y, map_sub]
  abel

theorem part1a (P A : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedRing A]
    [NormedAlgebra ℝ A] (Φ : P → A → P)
    (hΦ : ContDiff ℝ 2 (fun q : P × A => Φ q.1 q.2)) (h1 : ∀ p : P, Φ p 1 = p)
    (hact : ∀ (p : P) (g h : A), Φ (Φ p g) h = Φ p (g * h)) (X Y : A) (p : P) :
    lieBracketVF (fundRight Φ X) (fundRight Φ Y) p = fundRight Φ (algBracket X Y) p := by
  have := core Φ hΦ h1 (ContinuousLinearMap.mul ℝ A) (fun Y => by simp) (fun g => by simp)
    (fun p g h => by simpa using hact p g h) X Y p
  have e : (ContinuousLinearMap.mul ℝ A) X Y - (ContinuousLinearMap.mul ℝ A) Y X =
      algBracket X Y := by simp [algBracket]
  rw [e] at this
  exact this

theorem part1b (M A : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedRing A]
    [NormedAlgebra ℝ A] (Ψ : A → M → M)
    (hΨ : ContDiff ℝ 2 (fun q : A × M => Ψ q.1 q.2)) (h1 : ∀ p : M, Ψ 1 p = p)
    (hact : ∀ (g h : A) (p : M), Ψ g (Ψ h p) = Ψ (g * h) p) (X Y : A) (p : M) :
    lieBracketVF (fundLeft Ψ X) (fundLeft Ψ Y) p = -fundLeft Ψ (algBracket X Y) p ∧
    lieBracketVF (negFundLeft Ψ X) (negFundLeft Ψ Y) p = negFundLeft Ψ (algBracket X Y) p := by
  have hΘ : ContDiff ℝ 2 (fun q : M × A => Ψ q.2 q.1) :=
    hΨ.comp (contDiff_snd.prodMk contDiff_fst)
  have key := core (fun p g => Ψ g p) hΘ h1 (ContinuousLinearMap.mul ℝ A).flip
    (fun Y => by simp) (fun g => by simp) (fun p g h => by simpa using hact h g p) X Y p
  have k1 : lieBracketVF (fundLeft Ψ X) (fundLeft Ψ Y) p = -fundLeft Ψ (algBracket X Y) p := by
    have e : ((ContinuousLinearMap.mul ℝ A).flip X Y - (ContinuousLinearMap.mul ℝ A).flip Y X)
        = -(X * Y - Y * X) := by simp
    rw [e, map_neg] at key
    exact key
  refine ⟨k1, ?_⟩
  have hn : ∀ Z : A, negFundLeft Ψ Z = fun q => -fundLeft Ψ Z q := fun Z => rfl
  rw [← neg_neg (negFundLeft Ψ (algBracket X Y) p)]
  unfold negFundLeft
  rw [neg_neg, ← k1]
  unfold lieBracketVF
  rw [fderiv_fun_neg, fderiv_fun_neg]
  simp

/-! Part 2 -/

theorem fund_formula {B A : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedRing A]
    [NormedAlgebra ℝ A] (b : B) (g X : A) :
    fundRight (principalRightAction (B := B) (A := A)) X (b, g) = (0, g * X) := by
  have h : HasFDerivAt (fun h : A => (b, g * h))
      ((0 : A →L[ℝ] B).prod (ContinuousLinearMap.mul ℝ A g)) 1 :=
    (hasFDerivAt_const b 1).prodMk (ContinuousLinearMap.mul ℝ A g).hasFDerivAt
  unfold fundRight
  have e : principalRightAction (B := B) (A := A) (b, g) = fun h : A => (b, g * h) := rfl
  rw [e, h.fderiv]
  simp

theorem vert_iff {B A : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedRing A]
    [NormedAlgebra ℝ A] (v : B × A) : v ∈ verticalSubspace (B := B) (A := A) ↔ v.1 = 0 := by
  simp [verticalSubspace]

theorem vert_fderiv {B A : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedRing A]
    [NormedAlgebra ℝ A] (V : B × A → B × A) (hV : ContDiff ℝ 1 V) (hv : IsVerticalVF V)
    (u w : B × A) : (fderiv ℝ V u w).1 = 0 := by
  have hd : HasFDerivAt V (fderiv ℝ V u) u := ((hV.differentiable (by norm_num)) u).hasFDerivAt
  have h1 := hd.fst
  have e : (fun x => (V x).1) = fun _ => (0 : B) := funext fun x => (vert_iff _).1 (hv x)
  rw [e] at h1
  have := congrArg (fun T => T w) (h1.unique (hasFDerivAt_const (0 : B) u))
  simpa using this

theorem part2 (B A : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedRing A]
    [NormedAlgebra ℝ A] [Nontrivial A] :
      (∀ (b : B) (g X : A),
        fundRight (principalRightAction (B := B) (A := A)) X (b, g) = (0, g * X)) ∧
      (∀ X : A, IsVerticalVF (fundRight (principalRightAction (B := B) (A := A)) X)) ∧
      (∀ (b : B) (g : Aˣ),
        Function.Injective (fun X : A =>
          fundRight (principalRightAction (B := B) (A := A)) X (b, (g : A))) ∧
        ∀ v ∈ verticalSubspace (B := B) (A := A),
          ∃! X : A, fundRight (principalRightAction (B := B) (A := A)) X (b, (g : A)) = v) ∧
      (∀ (V₁ V₂ : B × A → B × A) (f : B × A → ℝ),
        ContDiff ℝ 1 V₁ → ContDiff ℝ 1 V₂ →
        IsVerticalVF V₁ → IsVerticalVF V₂ →
        IsVerticalVF (V₁ + V₂) ∧
        IsVerticalVF (fun u => f u • V₁ u) ∧
        IsVerticalVF (lieBracketVF V₁ V₂)) ∧
      (Function.Injective (fun X : A =>
        fundRight (principalRightAction (B := B) (A := A)) X) ∧
       ∃ Y : B × A → B × A,
        ContDiff ℝ 2 Y ∧ IsVerticalVF Y ∧
        ∀ X : A, Y ≠ fundRight (principalRightAction (B := B) (A := A)) X) := by
  refine ⟨fund_formula, ?_, ?_, ?_, ?_⟩
  · intro X u
    rw [vert_iff]
    obtain ⟨b, g⟩ := u
    rw [fund_formula]
  · intro b g
    constructor
    · intro X Y h
      simp only [fund_formula, Prod.mk.injEq, true_and] at h
      have := congrArg (fun z => (↑g⁻¹ : A) * z) h
      simpa [← mul_assoc] using this
    · intro v hv
      rw [vert_iff] at hv
      refine ⟨(↑g⁻¹ : A) * v.2, ?_, ?_⟩
      · simp only [fund_formula, ← mul_assoc, Units.mul_inv, one_mul]
        ext
        · exact hv.symm
        · rfl
      · intro X hX
        rw [fund_formula] at hX
        rw [← hX]
        simp [← mul_assoc]
  · intro V₁ V₂ f h1 h2 hv1 hv2
    refine ⟨?_, ?_, ?_⟩
    · intro u
      rw [vert_iff]
      have a := (vert_iff _).1 (hv1 u)
      have b := (vert_iff _).1 (hv2 u)
      simp [a, b]
    · intro u
      rw [vert_iff]
      have a := (vert_iff _).1 (hv1 u)
      simp [a]
    · intro u
      rw [vert_iff]
      unfold lieBracketVF
      simp [vert_fderiv V₁ h1 hv1, vert_fderiv V₂ h2 hv2]
  · constructor
    · intro X Y h
      have := congrFun h ((0 : B), (1 : A))
      simp only [fund_formula, one_mul] at this
      exact (Prod.mk.inj this).2
    · refine ⟨fun _ => ((0 : B), (1 : A)), contDiff_const, ?_, ?_⟩
      · intro u
        rw [vert_iff]
      · intro X h
        have := congrFun h ((0 : B), (0 : A))
        simp only [fund_formula, zero_mul] at this
        exact one_ne_zero (Prod.mk.inj this).2

/-! Part 3 -/

theorem part3 (B A : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedRing A]
    [NormedAlgebra ℝ A] (ω : B × A → (B × A →L[ℝ] A)) (hω : IsPrincipalConnection ω)
    (b : B) (g : Aˣ) :
        let u : B × A := (b, (g : A))
        let Hu : Submodule ℝ (B × A) := LinearMap.ker (ω u).toLinearMap
        verticalSubspace (B := B) (A := A) ⊓ Hu = ⊥ ∧
        verticalSubspace (B := B) (A := A) ⊔ Hu = ⊤ ∧
        ∀ X : B × A → B × A,
          let XV : B × A := fundRight principalRightAction (ω u (X u)) u
          let XH : B × A := X u - XV
          XV ∈ verticalSubspace (B := B) (A := A) ∧
          XH ∈ Hu ∧
          X u = XV + XH ∧
          ∀ (v h : B × A),
            v ∈ verticalSubspace (B := B) (A := A) → h ∈ Hu → X u = v + h →
            v = XV ∧ h = XH := by
  intro u Hu
  have hmemH : ∀ w, w ∈ Hu ↔ ω u w = 0 := fun w => by simp [Hu]
  have hfV : ∀ Z : A, fundRight principalRightAction Z u ∈ verticalSubspace (B := B) (A := A) :=
    fun Z => by rw [vert_iff]; show (fundRight principalRightAction Z (b, (g : A))).1 = 0
                rw [fund_formula]
  have hω' : ∀ Z : A, ω u (fundRight principalRightAction Z u) = Z := fun Z => hω b g Z
  -- every vertical vector is fundamental
  have hvf : ∀ v, v ∈ verticalSubspace (B := B) (A := A) →
      v = fundRight principalRightAction (ω u v) u := by
    intro v hv
    rw [vert_iff] at hv
    have e : v = fundRight principalRightAction ((↑g⁻¹ : A) * v.2) u := by
      show v = fundRight principalRightAction ((↑g⁻¹ : A) * v.2) (b, (g : A))
      rw [fund_formula, ← mul_assoc, Units.mul_inv, one_mul]
      ext
      · exact hv
      · rfl
    conv_rhs => rw [e, hω']
    exact e
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro v hv
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv
    rw [hvf v h1, (hmemH v).1 h2, Submodule.mem_bot]
    show fundRight principalRightAction 0 (b, (g : A)) = 0
    rw [fund_formula]
    simp
  · rw [eq_top_iff]
    intro w _
    refine Submodule.mem_sup.2 ⟨fundRight principalRightAction (ω u w) u, hfV _,
      w - fundRight principalRightAction (ω u w) u, ?_, by abel⟩
    rw [hmemH, map_sub, hω', sub_self]
  · intro X XV XH
    have hXH : XH ∈ Hu := by
      rw [hmemH]
      show ω u (X u - fundRight principalRightAction (ω u (X u)) u) = 0
      rw [map_sub, hω', sub_self]
    refine ⟨hfV _, hXH, by simp [XH], ?_⟩
    intro v h hv hh hX
    have e1 : ω u (X u) = ω u v := by
      rw [hX, map_add, (hmemH h).1 hh, add_zero]
    have hvXV : v = XV := by
      show v = fundRight principalRightAction (ω u (X u)) u
      rw [e1]
      exact hvf v hv
    refine ⟨hvXV, ?_⟩
    show h = X u - XV
    rw [hX, ← hvXV]
    abel

/-! Part 4 -/

theorem part4 : jordanNegId 0 0 * jordanNegId 1 1 - jordanNegId 0 1 * jordanNegId 1 0 = 1 ∧
      ∀ M : Fin 2 → Fin 2 → ℝ, matMul2 M M ≠ jordanNegId := by
  refine ⟨by simp [jordanNegId], ?_⟩
  intro M h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [matMul2, jordanNegId] at h00 h01 h10 h11
  have hc : M 1 0 * (M 0 0 + M 1 1) = 0 := by linarith
  have hb : M 0 1 * (M 0 0 + M 1 1) = 1 := by linarith
  have hs : M 0 0 + M 1 1 ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hb; exact zero_ne_one hb
  have hc0 : M 1 0 = 0 := by
    rcases mul_eq_zero.1 hc with h | h
    · exact h
    · exact absurd h hs
  rw [hc0] at h00
  nlinarith [sq_nonneg (M 0 0)]

end OMA.P_mo_374578

theorem OMA.solution : type_of% @OMA.S_mo_374578.main :=
  ⟨fun P A _ _ _ _ Φ hΦ h1 hact X Y p => OMA.P_mo_374578.part1a P A Φ hΦ h1 hact X Y p,
    fun M A _ _ _ _ Ψ hΨ h1 hact X Y p => OMA.P_mo_374578.part1b M A Ψ hΨ h1 hact X Y p,
    fun B A _ _ _ _ _ => OMA.P_mo_374578.part2 B A,
    fun B A _ _ _ _ ω hω b g => OMA.P_mo_374578.part3 B A ω hω b g,
    OMA.P_mo_374578.part4⟩
